//! Static linking of independently verified bytecode modules.
//! Host calls become internal calls only through explicit exact-type bindings.
use crate::{Body,Instruction,Program,VerifyLimits};
use ogma_diagnostics::{Diagnostic,Span,source_map::SourceMap};
use std::collections::{BTreeMap,BTreeSet};
pub struct Library<'a>{pub namespace:&'a str,pub program:&'a Program}
/// The import is a complete host capability name, not an implicit name match.
/// Function IDs are local to the selected library. Body zero is not callable.
pub struct Binding<'a>{pub import:&'a str,pub library:usize,pub function:usize}
/// Select the input artifact whose imports a binding is allowed to replace.
/// Library indices refer to the exact supplied library list.
#[derive(Debug,Clone,Copy,PartialEq,Eq,PartialOrd,Ord)]
pub enum Importer{Entry,Library(usize)}
pub struct ScopedBinding<'a>{pub importer:Importer,pub binding:Binding<'a>}
#[derive(Clone,Copy,PartialEq,Eq,PartialOrd,Ord)]
enum Scope{Global,Local(Importer)}
fn error(message:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},message)}
fn identifier(s:&str)->bool{
    let mut bytes=s.bytes();
    s.len()<=256&&bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')&&bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_')
}
/// Libraries contribute only function bodies; their entry code is never run.
/// Unbound host calls remain explicit external capabilities. The complete
/// linked result is reverified, preserving the original artifact format.
/// All inputs must either have source maps or all omit them.
pub fn link(entry:&Program,libraries:&[Library<'_>],bindings:&[Binding<'_>],limits:VerifyLimits)->Result<Program,Diagnostic>{
    if bindings.len()>4096{return Err(error("link metadata capacity exceeded"));}
    link_impl(entry,libraries,bindings.iter().map(|b|(Scope::Global,b)),false,limits)
}
/// Bind each input artifact independently. Identical import names in two
/// artifacts may resolve to different functions, even with different types.
/// Unbound imports retain their original host capability identity.
pub fn link_scoped(entry:&Program,libraries:&[Library<'_>],bindings:&[ScopedBinding<'_>],limits:VerifyLimits)->Result<Program,Diagnostic>{
    if bindings.len()>4096{return Err(error("link metadata capacity exceeded"));}
    link_impl(entry,libraries,bindings.iter().map(|b|(Scope::Local(b.importer),&b.binding)),true,limits)
}
fn link_impl<'a,'b>(entry:&Program,libraries:&[Library<'_>],bindings:impl Iterator<Item=(Scope,&'b Binding<'a>)>,scoped:bool,limits:VerifyLimits)->Result<Program,Diagnostic> where 'a:'b{
    if libraries.len()>4095{return Err(error("link metadata capacity exceeded"));}
    let mapped=entry.source_map().is_some();
    let mut names=BTreeSet::new();
    let mut namespaces=BTreeSet::new();
    let mut bases=Vec::with_capacity(libraries.len());
    let mut count=entry.bodies().len();
    let mut instructions=entry.instruction_count();
    for lib in libraries{
        if !identifier(lib.namespace)||!namespaces.insert(lib.namespace){return Err(error("invalid or duplicate library namespace"));}
        if lib.program.source_map().is_some()!=mapped{return Err(error("cannot link mixed mapped and unmapped modules"));}
        bases.push(count-1);
        count=count.checked_add(lib.program.bodies().len()-1).filter(|n|*n<=4096).ok_or_else(||error("linked body limit exceeded"))?;
        instructions=instructions.checked_add(lib.program.instruction_count()-lib.program.instructions().len())
            .filter(|n|*n<=limits.instructions).ok_or_else(||error("linked instruction limit exceeded"))?;
    }
    if instructions>limits.instructions{return Err(error("linked instruction limit exceeded"));}
    let mut imports=BTreeMap::<Scope,BTreeMap<&str,(usize,&Body,usize)>>::new();
    let mut import_count=0usize;
    for (scope,binding) in bindings{
        if matches!(scope,Scope::Local(Importer::Library(i)) if i>=libraries.len()){return Err(error("invalid binding importer"));}
        let lib=libraries.get(binding.library).ok_or_else(||error("invalid binding library"))?;
        let body=lib.program.bodies().get(binding.function).filter(|b|b.result.is_some()).ok_or_else(||error("invalid binding function"))?;
        if imports.entry(scope).or_default().insert(binding.import,(bases[binding.library]+binding.function,body,import_count)).is_some(){return Err(error("duplicate import binding"));}
        import_count+=1;
    }
    let mut used=vec![false;import_count];
    let mut map=SourceMap::default();
    let mut bodies=Vec::with_capacity(count);
    let mut append=|program:&Program,namespace:&str,base:usize,skip:usize,importer:Importer|->Result<(),Diagnostic>{
        let scope=if scoped{Scope::Local(importer)}else{Scope::Global};
        let offset=match program.source_map(){Some(source)=>map.append_map(source)?,None=>0};
        for original in program.bodies().iter().skip(skip){
            let mut body:Body=original.clone();
            if !namespace.is_empty(){body.name=format!("{namespace}.{}",body.name);}
            if !names.insert(body.name.clone()){return Err(error("duplicate linked body name"));}
            if body.slots>limits.slots{return Err(error("linked slot limit exceeded"));}
            for loc in &mut body.code{
                loc.span.start=loc.span.start.checked_add(offset).ok_or_else(||error("linked source offset overflow"))?;
                loc.span.end=loc.span.end.checked_add(offset).ok_or_else(||error("linked source offset overflow"))?;
                match &loc.instruction{
                    Instruction::Call(id)=>loc.instruction=Instruction::Call(base+*id),
                    Instruction::HostCall(sig)=>{
                        if let Some((id,target,index))=imports.get(&scope).and_then(|names|names.get(sig.name.as_str())){
                            if sig.params!=target.params||Some(sig.result)!=target.result{
                                let e=Diagnostic::new(loc.span,"linked import signature mismatch");
                                return Err(if mapped{map.annotate(e)}else{e});
                            }
                            used[*index]=true;
                            loc.instruction=Instruction::Call(*id);
                        }
                    }
                    _=>{}
                }
            }
            bodies.push(body);
        }
        Ok(())
    };
    append(entry,"",0,0,Importer::Entry)?;
    for (i,lib) in libraries.iter().enumerate(){append(lib.program,lib.namespace,bases[i],1,Importer::Library(i))?;}
    if used.contains(&false){return Err(error("unused import binding"));}
    let program=Program::module(bodies,limits).map_err(|e|if mapped{map.annotate(e)}else{e})?;
    if mapped{program.with_source_map(map)}else{Ok(program)}
}

/// Conservative, structural dependency closure. All instructions in a
/// retained body count, even dead blocks, because the verifier also checks
/// their references. Optimize dead control flow first for a tighter result.
#[derive(Debug)]
pub struct Reachability{
    pub bodies:Vec<usize>,
    pub hosts:Vec<std::sync::Arc<crate::HostSignature>>,
}
/// Unique structural edges in one verified body, built lazily and shared
/// with immutable clones of its owning Program. Dead blocks are included.
#[derive(Debug)]
pub(crate) struct BodyDependencies{
    calls:Box<[usize]>,
    hosts:Box<[std::sync::Arc<crate::HostSignature>]>,
}
impl BodyDependencies{
    pub(crate) fn build(body:&Body)->Self{
        let mut calls=BTreeSet::new();
        let mut hosts=BTreeMap::new();
        for loc in &body.code{
            match &loc.instruction{
                Instruction::Call(id)=>{calls.insert(*id);}
                Instruction::HostCall(sig)=>{hosts.entry(sig.name.as_str()).or_insert_with(||sig.clone());}
                _=>{}
            }
        }
        Self{calls:calls.into_iter().collect(),hosts:hosts.into_values().collect()}
    }
}
/// Body zero is always retained; additional roots preserve independently
/// callable functions. No call graph recursion on the host stack.
pub fn reachability(program:&Program,roots:&[usize])->Result<Reachability,Diagnostic>{
    closure(program,roots,true)
}
/// Analyze exactly the supplied roots, without implicitly adding module
/// entry. Used for direct invocation capability checks. Like reachability,
/// includes structural references in dead blocks of retained bodies.
pub fn dependencies(program:&Program,roots:&[usize])->Result<Reachability,Diagnostic>{
    closure(program,roots,false)
}
fn closure(program:&Program,roots:&[usize],entry:bool)->Result<Reachability,Diagnostic>{
    if roots.len()>4096{return Err(error("retained root count exceeded"));}
    let mut seen=vec![false;program.bodies().len()];
    let mut pending=Vec::new();
    // Mark on insertion, not removal, so repeated edges never grow the queue
    // beyond the number of bodies.
    for id in entry.then_some(0).into_iter().chain(roots.iter().copied()){
        let present=seen.get_mut(id).ok_or_else(||error("invalid retained function"))?;
        if !*present{*present=true;pending.push(id);}
    }
    let mut hosts=BTreeMap::new();
    while let Some(id)=pending.pop(){
        let dependencies=program.body_dependencies(id);
        for &target in &dependencies.calls{
            if !seen[target]{seen[target]=true;pending.push(target);}
        }
        for sig in &dependencies.hosts{hosts.entry(sig.name.as_str()).or_insert_with(||sig.clone());}
    }
    Ok(Reachability{bodies:seen.iter().enumerate().filter_map(|(i,b)|b.then_some(i)).collect(),
        hosts:hosts.into_values().collect()})
}
/// Compact the program after computing the dependency closure. The returned
/// remap is indexed by original body ID; None means removed. The caller
/// must update any saved direct-invocation IDs. Source maps are preserved.
pub fn retain(program:&Program,roots:&[usize],limits:VerifyLimits)->Result<(Program,Vec<Option<usize>>),Diagnostic>{
    let analysis=reachability(program,roots)?;
    let mut remap=vec![None;program.bodies().len()];
    for (new,&old) in analysis.bodies.iter().enumerate(){remap[old]=Some(new);}
    if analysis.bodies.len()==program.bodies().len(){
        program.check_limits(limits)?;
        return Ok((program.clone(),remap));
    }
    let mut count=0usize;
    for &id in &analysis.bodies{
        let body=&program.bodies()[id];
        count=count.checked_add(body.code.len()).filter(|n|*n<=limits.instructions)
            .ok_or_else(||error("retained instruction limit exceeded"))?;
        if body.slots>limits.slots{return Err(error("retained slot limit exceeded"));}
    }
    let mut bodies=Vec::with_capacity(analysis.bodies.len());
    for id in analysis.bodies{
        let mut body=program.bodies()[id].clone();
        for loc in &mut body.code{
            if let Instruction::Call(target)=&mut loc.instruction{
                *target=remap[*target].ok_or_else(||error("missing retained call target"))?;
            }
        }
        bodies.push(body);
    }
    let result=Program::module(bodies,limits)?;
    let result=match program.source_map(){Some(map)=>result.with_source_map(map.clone())?,None=>result};
    Ok((result,remap))
}


#[cfg(test)]
mod dependency_cache_tests{
    use super::*;
    use crate::{Located,Type,Value,HostSignature};
    use std::sync::Arc;
    #[test]fn dependency_cache_is_lazy_shared_and_uses_unique_structural_edges(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let sig=Arc::new(HostSignature{name:"external".into(),params:vec![],result:Type::Int});
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![loc(Instruction::Halt)]},
            Body{name:"a".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![
                loc(Instruction::Call(2)),loc(Instruction::Pop),loc(Instruction::Call(2)),loc(Instruction::Return)]},
            Body{name:"b".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![
                loc(Instruction::HostCall(sig.clone())),loc(Instruction::Return),
                loc(Instruction::HostCall(sig.clone())),loc(Instruction::Return)]},
            Body{name:"unused".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![
                loc(Instruction::Push(Value::Int(7))),loc(Instruction::Return)]},
        ],VerifyLimits::default()).unwrap();
        assert!(p.dependencies.get().is_none());
        let cloned=p.clone();
        let result=dependencies(&p,&[1]).unwrap();
        assert_eq!(result.bodies,[1,2]);assert_eq!(result.hosts.len(),1);
        assert!(Arc::ptr_eq(&result.hosts[0],&sig));
        let cache=p.dependencies.get().unwrap();
        assert!(cache[0].get().is_none());assert!(cache[3].get().is_none());
        assert_eq!(cache[1].get().unwrap().calls.as_ref(),&[2]);
        assert_eq!(cache[2].get().unwrap().hosts.len(),1);
        assert!(std::ptr::eq(p.body_dependencies(1),cloned.body_dependencies(1)));
        std::thread::scope(|s|{
            let a=s.spawn(||dependencies(&p,&[1]).unwrap());
            let b=s.spawn(||reachability(&cloned,&[1]).unwrap());
            assert_eq!(a.join().unwrap().bodies,[1,2]);
            assert_eq!(b.join().unwrap().bodies,[0,1,2]);
        });
        let (q,_)=retain(&p,&[1],VerifyLimits::default()).unwrap();
        assert!(q.dependencies.get().is_none());
        assert_eq!(reachability(&q,&[1]).unwrap().bodies,[0,1,2]);
    }
}
