//! Static linking of independently verified bytecode modules.
//! Host calls become internal calls only through explicit exact-type bindings.
use crate::{Body,Instruction,Program,VerifyLimits,Value,MAX_MODULE_STRING_BYTES,MAX_MODULE_HOST_BYTES};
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
const MAX_LINK_WORK:usize=128*1024*1024;
fn charge(work:&mut usize,n:usize)->Result<(),Diagnostic>{
    *work=work.checked_sub(n).ok_or_else(||error("link work limit exceeded"))?;
    Ok(())
}
/// Namespace prefix accepted by the linker and its command-line adapter.
pub fn valid_namespace(s:&str)->bool{
    let mut bytes=s.bytes();
    s.len()<=256&&bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')&&bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_')
}
/// Libraries contribute only function bodies; their entry code is never run.
/// Unbound host calls remain explicit external capabilities. The complete
/// linked result is reverified, preserving the original artifact format.
/// All inputs must either have source maps or all omit them.
pub fn link(entry:&Program,libraries:&[Library<'_>],bindings:&[Binding<'_>],limits:VerifyLimits)->Result<Program,Diagnostic>{
    let mut work=MAX_LINK_WORK;
    link_with_remaining(entry,libraries,bindings,limits,&mut work)
}
/// Share link planning, relocation and verification work with other calls.
pub fn link_with_remaining(entry:&Program,libraries:&[Library<'_>],bindings:&[Binding<'_>],limits:VerifyLimits,remaining:&mut usize)->Result<Program,Diagnostic>{
    if bindings.len()>4096{return Err(error("link metadata capacity exceeded"));}
    let allowance=(*remaining).min(MAX_LINK_WORK);
    let mut work=allowance;
    let result=link_impl(entry,libraries,bindings.iter().map(|b|(Scope::Global,b)),false,limits,&mut work);
    *remaining-=allowance-work;
    result
}
/// Bind each input artifact independently. Identical import names in two
/// artifacts may resolve to different functions, even with different types.
/// Unbound imports retain their original host capability identity.
pub fn link_scoped(entry:&Program,libraries:&[Library<'_>],bindings:&[ScopedBinding<'_>],limits:VerifyLimits)->Result<Program,Diagnostic>{
    let mut work=MAX_LINK_WORK;
    link_scoped_with_remaining(entry,libraries,bindings,limits,&mut work)
}
/// Scoped equivalent of link_with_remaining.
pub fn link_scoped_with_remaining(entry:&Program,libraries:&[Library<'_>],bindings:&[ScopedBinding<'_>],limits:VerifyLimits,remaining:&mut usize)->Result<Program,Diagnostic>{
    if bindings.len()>4096{return Err(error("link metadata capacity exceeded"));}
    let allowance=(*remaining).min(MAX_LINK_WORK);
    let mut work=allowance;
    let result=link_impl(entry,libraries,bindings.iter().map(|b|(Scope::Local(b.importer),&b.binding)),true,limits,&mut work);
    *remaining-=allowance-work;
    result
}
fn link_impl<'a,'b>(entry:&Program,libraries:&[Library<'_>],bindings:impl Iterator<Item=(Scope,&'b Binding<'a>)>,scoped:bool,limits:VerifyLimits,work:&mut usize)->Result<Program,Diagnostic> where 'a:'b{
    if libraries.len()>=crate::MAX_MODULE_BODIES{return Err(error("link metadata capacity exceeded"));}
    charge(work,libraries.len())?;
    let mapped=entry.source_map().is_some();
    let mut names=BTreeSet::new();
    let mut namespaces=BTreeSet::new();
    let mut bases=Vec::with_capacity(libraries.len());
    let mut count=entry.bodies().len();
    let mut instructions=entry.instruction_count();
    for lib in libraries{
        if !valid_namespace(lib.namespace)||!namespaces.insert(lib.namespace){return Err(error("invalid or duplicate library namespace"));}
        charge(work,lib.namespace.len())?;
        if lib.program.source_map().is_some()!=mapped{return Err(error("cannot link mixed mapped and unmapped modules"));}
        bases.push(count-1);
        count=count.checked_add(lib.program.bodies().len()-1).filter(|n|*n<=crate::MAX_MODULE_BODIES).ok_or_else(||error("linked body limit exceeded"))?;
        instructions=instructions.checked_add(lib.program.instruction_count()-lib.program.instructions().len())
            .filter(|n|*n<=limits.instructions).ok_or_else(||error("linked instruction limit exceeded"))?;
    }
    if instructions>limits.instructions{return Err(error("linked instruction limit exceeded"));}
    // Admit the retained body table and all instruction planning/rewrite
    // scans before cloning any code. The final mapped span scan is
    // admitted by the same budget at attachment.
    charge(work,count)?;
    charge(work,instructions.checked_mul(2).ok_or_else(||error("link work limit exceeded"))?)?;
    let mut imports=BTreeMap::<Scope,BTreeMap<&str,(usize,&Body,usize)>>::new();
    let mut import_count=0usize;
    for (scope,binding) in bindings{
        if !crate::HostSignature::valid_name(binding.import){return Err(error("invalid import binding name"));}
        charge(work,binding.import.len()+1)?;
        if matches!(scope,Scope::Local(Importer::Library(i)) if i>=libraries.len()){return Err(error("invalid binding importer"));}
        let lib=libraries.get(binding.library).ok_or_else(||error("invalid binding library"))?;
        let body=lib.program.bodies().get(binding.function).filter(|b|b.result.is_some()).ok_or_else(||error("invalid binding function"))?;
        if imports.entry(scope).or_default().insert(binding.import,(bases[binding.library]+binding.function,body,import_count)).is_some(){return Err(error("duplicate import binding"));}
        import_count+=1;
    }
    let mut used=vec![false;import_count];
    let mut map=SourceMap::default();
    // Plan the entire retained module before cloning any instruction
    // vectors. Bound imports become internal calls and consume no host
    // metadata in the output; skipped library entries consume neither.
    let mut planned=Vec::with_capacity(count);
    let mut strings=0usize;
    let mut hosts=0usize;
    let mut host_names=BTreeMap::new();
    let inputs=std::iter::once((entry,"",0,0,Importer::Entry))
        .chain(libraries.iter().enumerate().map(|(i,lib)|(lib.program,lib.namespace,bases[i],1,Importer::Library(i))));
    for (program,namespace,base,skip,importer) in inputs{
        let scope=if scoped{Scope::Local(importer)}else{Scope::Global};
        let offset=match program.source_map(){
            Some(source)=>{charge(work,source.encoded_len()?)?;map.append_map(source)?},
            None=>0,
        };
        for original in program.bodies().iter().skip(skip){
            let name_len=original.name.len()+if namespace.is_empty(){0}else{namespace.len()+1};
            if name_len>crate::MAX_BODY_NAME_BYTES{return Err(error("linked body name limit exceeded"));}
            charge(work,name_len)?;
            let name=if namespace.is_empty(){original.name.clone()}else{format!("{namespace}.{}",original.name)};
            if !names.insert(name.clone()){return Err(error("duplicate linked body name"));}
            if original.slots>limits.slots{return Err(error("linked slot limit exceeded"));}
            for loc in &original.code{
                let span=Span{
                    start:loc.span.start.checked_add(offset).ok_or_else(||error("linked source offset overflow"))?,
                    end:loc.span.end.checked_add(offset).filter(|n|*n<=u32::MAX as usize).ok_or_else(||error("linked source offset overflow"))?,
                };
                let at=|message:&str|{
                    let e=Diagnostic::new(span,message);
                    if mapped{map.annotate(e)}else{e}
                };
                match &loc.instruction{
                    Instruction::Push(Value::String(value))=>{
                        strings=strings.checked_add(value.len()).filter(|n|*n<=MAX_MODULE_STRING_BYTES)
                            .ok_or_else(||at("string constant limit exceeded"))?;
                    }
                    Instruction::HostCall(sig)=>{
                        charge(work,sig.name.len()+sig.params.len()+1)?;
                        if let Some((_,target,index))=imports.get(&scope).and_then(|names|names.get(sig.name.as_str())){
                            if sig.params!=target.params||Some(sig.result)!=target.result{
                                return Err(at("linked import signature mismatch"));
                            }
                            used[*index]=true;
                        }else{
                            hosts=hosts.checked_add(sig.name.len()+sig.params.len()+1).filter(|n|*n<=MAX_MODULE_HOST_BYTES)
                                .ok_or_else(||at("host signature budget exceeded"))?;
                            if let Some(old)=host_names.insert(sig.name.as_str(),sig.as_ref()){
                                if old!=sig.as_ref(){return Err(at("conflicting host signatures"));}
                            }
                        }
                    }
                    _=>{}
                }
            }
            planned.push((original,name,offset,base,scope));
        }
    }
    if used.contains(&false){return Err(error("unused import binding"));}
    let mut bodies=Vec::with_capacity(count);
    for (original,name,offset,base,scope) in planned{
        let mut body=original.clone();
        body.name=name;
        for loc in &mut body.code{
            // The complete plan already validated every relocated span
            // and resolved binding against immutable input programs.
            loc.span.start+=offset;loc.span.end+=offset;
            match &loc.instruction{
                Instruction::Call(id)=>loc.instruction=Instruction::Call(base+*id),
                Instruction::HostCall(sig)=>{
                    if let Some((id,_,_))=imports.get(&scope).and_then(|names|names.get(sig.name.as_str())){
                        loc.instruction=Instruction::Call(*id);
                    }
                }
                _=>{}
            }
        }
        bodies.push(body);
    }
    let program=Program::module_with_remaining(bodies,limits,work).map_err(|e|if mapped{map.annotate(e)}else{e})?;
    if mapped{program.with_source_map_with_remaining(map,work)}else{Ok(program)}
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
    let mut work=MAX_LINK_WORK;
    reachability_with_remaining(program,roots,&mut work)
}
/// Budgeted variant of reachability.
pub fn reachability_with_remaining(program:&Program,roots:&[usize],remaining:&mut usize)->Result<Reachability,Diagnostic>{
    closure_with_remaining(program,roots,true,remaining)
}
/// Analyze exactly the supplied roots, without implicitly adding module
/// entry. Used for direct invocation capability checks. Like reachability,
/// includes structural references in dead blocks of retained bodies.
pub fn dependencies(program:&Program,roots:&[usize])->Result<Reachability,Diagnostic>{
    let mut work=MAX_LINK_WORK;
    dependencies_with_remaining(program,roots,&mut work)
}
/// Charge deterministic logical work, even when a previous query has
/// populated the shared lazy dependency cache.
pub fn dependencies_with_remaining(program:&Program,roots:&[usize],remaining:&mut usize)->Result<Reachability,Diagnostic>{
    closure_with_remaining(program,roots,false,remaining)
}
fn closure_with_remaining(program:&Program,roots:&[usize],entry:bool,remaining:&mut usize)->Result<Reachability,Diagnostic>{
    let allowance=(*remaining).min(MAX_LINK_WORK);
    let mut work=allowance;
    let result=closure(program,roots,entry,&mut work);
    *remaining-=allowance-work;
    result
}
fn closure(program:&Program,roots:&[usize],entry:bool,work:&mut usize)->Result<Reachability,Diagnostic>{
    if roots.len()>4096{return Err(error("retained root count exceeded"));}
    charge(work,roots.len()+usize::from(entry))?;
    if roots.iter().any(|&id|id>=program.bodies().len()){return Err(error("invalid retained function"));}
    // Admit the seen table, lazy cache index and result enumeration.
    charge(work,program.bodies().len()*3)?;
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
        // Charge before lazy cache construction, equally for warm and
        // cold queries. Do not rescan instructions on warm queries.
        charge(work,program.bodies()[id].code.len())?;
        let dependencies=program.body_dependencies(id);
        charge(work,dependencies.calls.len()+dependencies.hosts.len())?;
        for &target in &dependencies.calls{
            if !seen[target]{seen[target]=true;pending.push(target);}
        }
        for sig in &dependencies.hosts{
            charge(work,sig.name.len()+sig.params.len()+1)?;
            hosts.entry(sig.name.as_str()).or_insert_with(||sig.clone());
        }
    }
    Ok(Reachability{bodies:seen.iter().enumerate().filter_map(|(i,b)|b.then_some(i)).collect(),
        hosts:hosts.into_values().collect()})
}
/// Compact the program after computing the dependency closure. The returned
/// remap is indexed by original body ID; None means removed. The caller
/// must update any saved direct-invocation IDs. Source maps are preserved.
pub fn retain(program:&Program,roots:&[usize],limits:VerifyLimits)->Result<(Program,Vec<Option<usize>>),Diagnostic>{
    let mut work=MAX_LINK_WORK;
    retain_with_remaining(program,roots,limits,&mut work)
}
/// Retain and reverify bodies using one caller-owned work allowance.
pub fn retain_with_remaining(program:&Program,roots:&[usize],limits:VerifyLimits,remaining:&mut usize)->Result<(Program,Vec<Option<usize>>),Diagnostic>{
    let allowance=(*remaining).min(MAX_LINK_WORK);
    let mut work=allowance;
    let result=retain_impl(program,roots,limits,&mut work);
    *remaining-=allowance-work;
    result
}
fn retain_impl(program:&Program,roots:&[usize],limits:VerifyLimits,work:&mut usize)->Result<(Program,Vec<Option<usize>>),Diagnostic>{
    let analysis=closure(program,roots,true,work)?;
    charge(work,program.bodies().len())?;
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
    charge(work,analysis.bodies.len())?;
    charge(work,count.checked_mul(2).ok_or_else(||error("link work limit exceeded"))?)?;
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
    let result=Program::module_with_remaining(bodies,limits,work)?;
    let result=match program.source_map(){Some(map)=>result.with_source_map_with_remaining(map.clone(),work)?,None=>result};
    Ok((result,remap))
}


#[cfg(test)]
mod dependency_cache_tests{
    use super::*;
    use crate::{Located,Type,Value,HostSignature};
    use std::sync::Arc;
    #[test]fn link_planning_and_verification_share_remaining_allowance(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let sig=Arc::new(HostSignature{name:"f".into(),params:vec![],result:Type::Int});
        let entry=Program::new(vec![loc(Instruction::HostCall(sig)),loc(Instruction::Pop),loc(Instruction::Halt)],0,limits).unwrap();
        let lib=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![loc(Instruction::Halt)]},
            Body{name:"f".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![loc(Instruction::Push(Value::Int(7))),loc(Instruction::Return)]},
        ],limits).unwrap();
        let libs=[Library{namespace:"lib",program:&lib}];
        let bindings=[Binding{import:"f",library:0,function:1}];
        let mut work=1000;
        let expected=link_with_remaining(&entry,&libs,&bindings,limits,&mut work).unwrap();
        let cost=1000-work;
        let mut exact=cost*2;
        for _ in 0..2{
            let result=link_with_remaining(&entry,&libs,&bindings,limits,&mut exact).unwrap();
            assert_eq!(crate::codec::encode(&result).unwrap(),crate::codec::encode(&expected).unwrap());
        }
        assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(link_with_remaining(&entry,&libs,&bindings,limits,&mut short).is_err());
        let mut planning=1;
        assert!(link_with_remaining(&entry,&libs,&bindings,limits,&mut planning).unwrap_err().message.contains("link work"));
        let scoped=[ScopedBinding{importer:Importer::Entry,binding:Binding{import:"f",library:0,function:1}}];
        let mut exact=cost;
        assert!(link_scoped_with_remaining(&entry,&libs,&scoped,limits,&mut exact).is_ok());
        assert_eq!(exact,0);
    }
    #[test]fn invalid_import_names_are_rejected_at_public_link_boundary(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let entry=Program::new(vec![loc(Instruction::Halt)],0,limits).unwrap();
        let lib=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![loc(Instruction::Halt)]},
            Body{name:"f".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![loc(Instruction::Push(Value::Int(1))),loc(Instruction::Return)]},
        ],limits).unwrap();
        let libs=[Library{namespace:"lib",program:&lib}];
        let long="a".repeat(257);
        for import in ["","a..b","a/b",long.as_str()]{
            let binding=Binding{import,library:0,function:1};
            assert!(link(&entry,&libs,&[binding],limits).unwrap_err().message.contains("invalid import binding name"));
            let binding=ScopedBinding{importer:Importer::Entry,binding:Binding{import,library:0,function:1}};
            assert!(link_scoped(&entry,&libs,&[binding],limits).unwrap_err().message.contains("invalid import binding name"));
        }
    }
    #[test]fn link_preflight_counts_only_retained_data_and_rejects_expanded_names(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let value=Value::String("x".repeat(crate::MAX_STRING_BYTES).into());
        let mut code=Vec::new();
        for _ in 0..MAX_MODULE_STRING_BYTES/crate::MAX_STRING_BYTES{
            code.push(loc(Instruction::Push(value.clone())));
            code.push(loc(Instruction::Pop));
        }
        code.push(loc(Instruction::Halt));
        let entry=Program::new(code,0,limits).unwrap();
        let lib=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![
                loc(Instruction::Push(value.clone())),loc(Instruction::Pop),loc(Instruction::Halt)]},
            Body{name:"f".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![
                loc(Instruction::Push(Value::Int(7))),loc(Instruction::Return)]},
        ],limits).unwrap();
        assert!(link(&entry,&[Library{namespace:"lib",program:&lib}],&[],limits).is_ok());
        let mut bodies=lib.bodies().to_vec();
        bodies[1].code.insert(0,loc(Instruction::Push(value)));
        bodies[1].code.insert(1,loc(Instruction::Pop));
        let extra=Program::module(bodies,limits).unwrap();
        assert!(link(&entry,&[Library{namespace:"lib",program:&extra}],&[],limits).unwrap_err().message.contains("string constant limit"));
        let mut bodies=lib.bodies().to_vec();bodies[1].name="x".repeat(4096);
        let long=Program::module(bodies,limits).unwrap();
        assert!(link(&entry,&[Library{namespace:"lib",program:&long}],&[],limits).unwrap_err().message.contains("linked body name limit"));
    }
    #[test]fn dependency_and_retention_budgets_are_cache_independent(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![loc(Instruction::Call(1)),loc(Instruction::Pop),loc(Instruction::Halt)]},
            Body{name:"used".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![loc(Instruction::Push(Value::Int(7))),loc(Instruction::Return)]},
            Body{name:"unused".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![loc(Instruction::Push(Value::Int(9))),loc(Instruction::Return)]},
        ],limits).unwrap();
        let mut short=1+3*3+2;
        assert!(reachability_with_remaining(&p,&[],&mut short).is_err());
        assert!(p.dependencies.get().is_none());
        let mut work=1024;
        assert_eq!(reachability_with_remaining(&p,&[],&mut work).unwrap().bodies,[0,1]);
        let cost=1024-work;
        let mut exact=cost*2;
        for _ in 0..2{assert!(reachability_with_remaining(&p,&[],&mut exact).is_ok());}
        assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(reachability_with_remaining(&p,&[],&mut short).is_err());
        let mut work=1024;
        let (q,remap)=retain_with_remaining(&p,&[],limits,&mut work).unwrap();
        assert_eq!(remap,[Some(0),Some(1),None]);assert_eq!(q.bodies().len(),2);
        let cost=1024-work;
        let mut exact=cost;
        assert!(retain_with_remaining(&p,&[],limits,&mut exact).is_ok());assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(retain_with_remaining(&p,&[],limits,&mut short).is_err());
        assert_eq!(p.bodies().len(),3);
    }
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
