//! Command-line adapter for explicit static bytecode linking.
use ogma::bytecode::{codec,link::{self,Library,Binding,Importer,ScopedBinding},HostSignature,Program,VerifyLimits};
use std::collections::{BTreeMap,BTreeSet};
type Error=Box<dyn std::error::Error>;
const MAX_INPUT:usize=64*1024*1024;
const MAX_LIBRARIES:usize=128;
// One operation-wide allowance, independent of the encoded input cap.
const MAX_OPERATION_WORK:usize=256*1024*1024;
fn load(path:&str,remaining:&mut usize,work:&mut usize)->Result<Program,Error>{
    let bytes=crate::read(path,(*remaining).min(codec::MAX_MODULE_BYTES))?;
    *remaining-=bytes.len();
    Ok(codec::decode_with_remaining(&bytes,VerifyLimits::default(),work)?)
}
pub fn run(args:&[String])->Result<(),Error>{
    if args.len()<2{return Err("usage: ogma link ENTRY OUTPUT [--library NAME FILE] [--bind IMPORT NAME FUNCTION | --bind-from FROM IMPORT NAME FUNCTION]".into());}
    if std::path::Path::new(&args[1]).file_name().is_none(){return Err("invalid output filename".into());}
    let mut specs=Vec::new();let mut binds=Vec::new();let mut scoped=Vec::new();let mut names=BTreeSet::new();
    let mut i=2;
    while i<args.len(){
        match args[i].as_str(){
            "--library" if i+2<args.len()=>{
                if specs.len()>=MAX_LIBRARIES{return Err("library count exceeded".into());}
                let name=args[i+1].as_str();let path=args[i+2].as_str();
                if !link::valid_namespace(name){return Err("invalid library namespace".into());}
                if !names.insert(name){return Err("duplicate library name".into());}
                if path=="-"{return Err("library input must be a file".into());}
                specs.push((name,path));i+=3;
            }
            "--bind" if i+3<args.len()=>{
                if binds.len()>=4096{return Err("binding count exceeded".into());}
                binds.push((args[i+1].as_str(),args[i+2].as_str(),args[i+3].as_str()));i+=4;
            }
            "--bind-from" if i+4<args.len()=>{
                if scoped.len()>=4096{return Err("binding count exceeded".into());}
                scoped.push((args[i+1].as_str(),args[i+2].as_str(),args[i+3].as_str(),args[i+4].as_str()));i+=5;
            }
            _=>return Err("invalid or incomplete link option".into()),
        }
    }
    if !binds.is_empty()&&!scoped.is_empty(){return Err("cannot mix global and scoped bindings".into());}
    // All binding metadata independent of decoded artifacts must pass
    // before reading entry/stdin or any library. This also keeps malformed
    // names out of ordered maps and avoids repeated failed lookups.
    let mut imports=BTreeSet::new();
    let validate=|import:&str,name:&str,function:&str|->Result<(),Error>{
        if !HostSignature::valid_name(import){return Err("invalid import binding name".into());}
        if !names.contains(name){return Err("unknown binding library".into());}
        if function.is_empty()||function.len()>ogma::bytecode::MAX_BODY_NAME_BYTES{return Err("invalid binding function name".into());}
        Ok(())
    };
    for &(import,name,function) in &binds{
        validate(import,name,function)?;
        if !imports.insert(("@entry",import)){return Err("duplicate import binding".into());}
    }
    for &(from,import,name,function) in &scoped{
        if from!="@entry"&&!names.contains(from){return Err("unknown binding importer".into());}
        validate(import,name,function)?;
        if !imports.insert((from,import)){return Err("duplicate import binding".into());}
    }
    let mut remaining=MAX_INPUT;
    let mut work=MAX_OPERATION_WORK;
    let entry=load(&args[0],&mut remaining,&mut work)?;
    let mut modules=Vec::with_capacity(specs.len());
    let mut indices=BTreeMap::new();
    for (name,path) in specs{
        indices.insert(name,modules.len());
        modules.push((name,load(path,&mut remaining,&mut work)?));
    }
    let libraries:Vec<_>=modules.iter().map(|(name,program)|Library{namespace:name,program}).collect();
    let resolve=|name:&str,function:&str|->Result<(usize,usize),Error>{
        let library=*indices.get(name).ok_or("unknown binding library")?;
        let mut candidates=modules[library].1.bodies().iter().enumerate().skip(1).filter(|(_,body)|body.name==function);
        let (id,_)=candidates.next().ok_or("unknown binding function")?;
        if candidates.next().is_some(){return Err("ambiguous binding function".into());}
        Ok((library,id))
    };
    let limits=VerifyLimits::default();
    let result=if scoped.is_empty(){
        let mut bindings=Vec::with_capacity(binds.len());
        for (import,name,function) in binds{
            let (library,id)=resolve(name,function)?;
            bindings.push(Binding{import,library,function:id});
        }
        link::link_with_remaining(&entry,&libraries,&bindings,limits,&mut work)?
    }else{
        let mut bindings=Vec::with_capacity(scoped.len());
        for (from,import,name,function) in scoped{
            let importer=if from=="@entry"{Importer::Entry}else{
                Importer::Library(*indices.get(from).ok_or("unknown binding importer")?)
            };
            let (library,id)=resolve(name,function)?;
            bindings.push(ScopedBinding{importer,binding:Binding{import,library,function:id}});
        }
        link::link_scoped_with_remaining(&entry,&libraries,&bindings,limits,&mut work)?
    };
    let artifact=codec::encode(&result)?;
    crate::publish::new_file(std::path::Path::new(&args[1]),&artifact)?;
    Ok(())
}
