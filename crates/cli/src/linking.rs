//! Command-line adapter for explicit static bytecode linking.
use ogma::bytecode::{codec,link::{self,Library,Binding},Program,VerifyLimits};
use std::collections::{BTreeMap,BTreeSet};
type Error=Box<dyn std::error::Error>;
const MAX_INPUT:usize=64*1024*1024;
const MAX_LIBRARIES:usize=128;
fn load(path:&str,remaining:&mut usize)->Result<Program,Error>{
    let bytes=crate::read(path,(*remaining).min(codec::MAX_MODULE_BYTES))?;
    *remaining-=bytes.len();
    Ok(codec::decode(&bytes,VerifyLimits::default())?)
}
pub fn run(args:&[String])->Result<(),Error>{
    if args.len()<2{return Err("usage: ogma link ENTRY OUTPUT [--library NAME FILE] [--bind IMPORT NAME FUNCTION]".into());}
    let mut specs=Vec::new();let mut binds=Vec::new();let mut names=BTreeSet::new();
    let mut i=2;
    while i<args.len(){
        match args[i].as_str(){
            "--library" if i+2<args.len()=>{
                if specs.len()>=MAX_LIBRARIES{return Err("library count exceeded".into());}
                let name=args[i+1].as_str();let path=args[i+2].as_str();
                if !names.insert(name){return Err("duplicate library name".into());}
                if path=="-"{return Err("library input must be a file".into());}
                specs.push((name,path));i+=3;
            }
            "--bind" if i+3<args.len()=>{
                if binds.len()>=4096{return Err("binding count exceeded".into());}
                binds.push((args[i+1].as_str(),args[i+2].as_str(),args[i+3].as_str()));i+=4;
            }
            _=>return Err("invalid or incomplete link option".into()),
        }
    }
    let mut remaining=MAX_INPUT;
    let entry=load(&args[0],&mut remaining)?;
    let mut modules=Vec::with_capacity(specs.len());
    let mut indices=BTreeMap::new();
    for (name,path) in specs{
        indices.insert(name,modules.len());
        modules.push((name,load(path,&mut remaining)?));
    }
    let libraries:Vec<_>=modules.iter().map(|(name,program)|Library{namespace:name,program}).collect();
    let mut bindings=Vec::with_capacity(binds.len());
    for (import,name,function) in binds{
        let library=*indices.get(name).ok_or("unknown binding library")?;
        let mut candidates=modules[library].1.bodies().iter().enumerate().skip(1).filter(|(_,body)|body.name==function);
        let (id,_)=candidates.next().ok_or("unknown binding function")?;
        if candidates.next().is_some(){return Err("ambiguous binding function".into());}
        bindings.push(Binding{import,library,function:id});
    }
    let result=link::link(&entry,&libraries,&bindings,VerifyLimits::default())?;
    let artifact=codec::encode(&result)?;
    crate::publish::new_file(std::path::Path::new(&args[1]),&artifact)?;
    Ok(())
}
