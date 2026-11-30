//! Explicit host-provided module loading and deterministic static linking.
//! No filesystem or network access is performed by this library.
use crate::{Diagnostic,Span,MAX_SOURCE_BYTES,lexer,parser,compiler,bytecode};
use parser::{Stmt,StmtKind,Expr,ExprKind};
use std::collections::{BTreeMap,BTreeSet};
use crate::source_map::SourceMap;

pub trait ModuleResolver {
    /// Resolve a validated single-component module identifier.
    fn load(&mut self,name:&str)->Result<String,String>;
}
#[derive(Debug,Clone,Copy)]
pub struct Limits{pub modules:usize,pub total_source_bytes:usize,pub depth:usize}
impl Default for Limits{fn default()->Self{Self{modules:128,total_source_bytes:4*MAX_SOURCE_BYTES,depth:32}}}
struct Unit{ast:Vec<Stmt>,imports:BTreeMap<String,Span>,functions:BTreeSet<String>,height:usize}
fn error(span:Span,module:&str,message:impl std::fmt::Display)->Diagnostic{Diagnostic::new(span,format!("module {module}: {message}"))}
fn valid_name(s:&str)->bool{
    let mut b=s.bytes();
    b.next().is_some_and(|c|c.is_ascii_alphabetic()||c==b'_')&&b.all(|c|c.is_ascii_alphanumeric()||c==b'_')&&s.len()<=128
}
fn parse_unit(name:&str,source:&str,library:bool,map:&mut SourceMap,origin:Span,budget:&mut compiler::AstBudget)->Result<Unit,Diagnostic>{
    if source.len()>MAX_SOURCE_BYTES{return Err(error(origin,name,"source size limit exceeded"));}
    let base=map.add(name,source)?;
    let shift=|span:Span|Span{start:base+span.start,end:base+span.end};
    let mut tokens=lexer::lex(source).map_err(|e|error(shift(e.span),name,e.message))?;
    for token in &mut tokens{token.span=shift(token.span);}
    let mut ast=parser::parse(tokens).map_err(|e|error(e.span,name,e.message))?;
    // Admit the unit before retaining it, cloning its export names or
    // visiting further imports. Include prospective namespace expansion.
    budget.admit(&ast,if library{name}else{""})?;
    let mut imports=BTreeMap::new();let mut functions=BTreeSet::new();
    for s in &ast{
        match &s.kind{
            StmtKind::Import(n)=>{
                if !valid_name(n)||imports.insert(n.clone(),s.span).is_some(){return Err(error(s.span,name,"invalid or duplicate import"));}
            }
            StmtKind::Function(n,..)|StmtKind::External(n,..)=>{
                if !functions.insert(n.clone()){return Err(error(s.span,name,"duplicate function"));}
            }
            _ if library=>return Err(error(s.span,name,"library modules may contain only imports and functions")),
            _=>{}
        }
    }
    ast.retain(|s|!matches!(s.kind,StmtKind::Import(_)));
    Ok(Unit{ast,imports,functions,height:1})
}
struct Loader<'a,R:?Sized>{resolver:&'a mut R,limits:Limits,units:BTreeMap<String,Unit>,active:BTreeSet<String>,bytes:usize,map:&'a mut SourceMap,budget:compiler::AstBudget}
impl<R:ModuleResolver+?Sized> Loader<'_,R>{
    fn visit(&mut self,name:&str,depth:usize,span:Span)->Result<usize,Diagnostic>{
        if self.active.contains(name){return Err(error(span,name,"cyclic import"));}
        let max_depth=self.limits.depth.min(128);
        if depth>max_depth{return Err(error(span,name,"module count or depth limit exceeded"));}
        if let Some(unit)=self.units.get(name){
            // A cached module may be reached through a longer import path.
            if unit.height>max_depth-depth+1{return Err(error(span,name,"module count or depth limit exceeded"));}
            return Ok(unit.height);
        }
        if self.units.len()+self.active.len()>=self.limits.modules.min(4096){
            return Err(error(span,name,"module count or depth limit exceeded"));
        }
        let source=self.resolver.load(name).map_err(|e|error(span,name,e))?;
        self.bytes=self.bytes.checked_add(source.len()).ok_or_else(||error(span,name,"source size overflow"))?;
        if self.bytes>self.limits.total_source_bytes{return Err(error(span,name,"aggregate source limit exceeded"));}
        let mut unit=parse_unit(name,&source,true,self.map,span,&mut self.budget)?;
        self.active.insert(name.to_owned());
        for (dep,span) in &unit.imports{unit.height=unit.height.max(1+self.visit(dep,depth+1,*span)?);}
        self.active.remove(name);let height=unit.height;self.units.insert(name.to_owned(),unit);Ok(height)
    }
}
/// Links imported function namespaces at AST level, then invokes the normal typed compiler.
/// Libraries have no initialization code or global state.
pub fn compile<R:ModuleResolver+?Sized>(entry:&str,resolver:&mut R,limits:Limits)->Result<bytecode::Program,Diagnostic>{
    compile_with_sources("<entry>",entry,resolver,limits).map(|(program,_)|program)
}
/// Compile linked source with a map that also resolves runtime diagnostics.
/// Source identities and offsets are deterministic for the same import graph.
pub fn compile_with_sources<R:ModuleResolver+?Sized>(entry_name:&str,entry:&str,resolver:&mut R,limits:Limits)->Result<(bytecode::Program,SourceMap),Diagnostic>{
    compile_with_sources_and_limits(entry_name,entry,resolver,limits,bytecode::VerifyLimits::default())
}
/// Apply module-loading and emitted-bytecode limits independently.
pub fn compile_with_sources_and_limits<R:ModuleResolver+?Sized>(entry_name:&str,entry:&str,resolver:&mut R,limits:Limits,bytecode_limits:bytecode::VerifyLimits)->Result<(bytecode::Program,SourceMap),Diagnostic>{
    let mut map=SourceMap::default();
    match compile_inner(entry_name,entry,resolver,limits,bytecode_limits,&mut map){
        Ok(program)=>program.with_source_map(map.clone()).map(|p|(p,map)),
        Err(e)=>Err(map.annotate(e)),
    }
}
fn compile_inner<R:ModuleResolver+?Sized>(entry_name:&str,entry:&str,resolver:&mut R,limits:Limits,bytecode_limits:bytecode::VerifyLimits,map:&mut SourceMap)->Result<bytecode::Program,Diagnostic>{
    let span=Span{start:0,end:0};
    if entry.len()>limits.total_source_bytes{return Err(error(span,entry_name,"aggregate source limit exceeded"));}
    let mut budget=compiler::AstBudget::default();
    let mut root=parse_unit(entry_name,entry,false,map,span,&mut budget)?;
    let mut loader=Loader{resolver,limits,units:BTreeMap::new(),active:BTreeSet::new(),bytes:entry.len(),map,budget};
    for (dep,span) in &root.imports{loader.visit(dep,1,*span)?;}
    let exports:BTreeMap<String,BTreeSet<String>>=loader.units.iter().map(|(n,u)|(n.clone(),u.functions.clone())).collect();
    rewrite_unit("",&mut root,&exports)?;
    let mut linked=root.ast;
    for (name,mut unit) in loader.units{rewrite_unit(&name,&mut unit,&exports)?;linked.extend(unit.ast);}
    compiler::compile_with_limits(&linked,bytecode_limits)
}
fn rewrite_unit(name:&str,unit:&mut Unit,exports:&BTreeMap<String,BTreeSet<String>>)->Result<(),Diagnostic>{
    let ns=Namespace{name,imports:&unit.imports,local:&unit.functions,exports};
    for s in &mut unit.ast{
        if let StmtKind::Function(n,_,_,body)=&mut s.kind{
            ns.stmt(body)?;
            if !name.is_empty(){*n=format!("{name}.{n}");}
        }else if let StmtKind::External(n,..)=&mut s.kind{
            if !name.is_empty(){*n=format!("{name}.{n}");}
        }else{ns.stmt(s)?;}
    }
    Ok(())
}
struct Namespace<'a>{name:&'a str,imports:&'a BTreeMap<String,Span>,local:&'a BTreeSet<String>,exports:&'a BTreeMap<String,BTreeSet<String>>}
impl Namespace<'_>{
    fn expr(&self,e:&mut Expr)->Result<(),Diagnostic>{
        match &mut e.kind{
            ExprKind::Call(n,args)=>{
                if let Some((module,function))=n.split_once('.'){
                    if !self.imports.contains_key(module){return Err(error(e.span,self.name,format!("module {module} not imported")));}
                    if !self.exports.get(module).is_some_and(|f|f.contains(function)){return Err(error(e.span,self.name,format!("unknown export {n}")));}
                }else if self.local.contains(n){
                    if !self.name.is_empty(){*n=format!("{}.{n}",self.name);}
                }else{return Err(error(e.span,self.name,format!("unknown local function {n}")));}
                for arg in args{self.expr(arg)?;}
            }
            ExprKind::Match(subject,arms)=>{self.expr(subject)?;for (_,arm) in arms{self.expr(arm)?;}}
            ExprKind::Conditional(c,a,b)=>{self.expr(c)?;self.expr(a)?;self.expr(b)?;}
            ExprKind::Array(items)=>{for item in items{self.expr(item)?;}}
            ExprKind::Index(a,b)=>{self.expr(a)?;self.expr(b)?;}
            ExprKind::Length(inner)|ExprKind::Unary(_,inner)=>self.expr(inner)?,
            ExprKind::Binary(_,a,b)=>{self.expr(a)?;self.expr(b)?;}
            ExprKind::Literal(_)|ExprKind::Name(_)=>{}
        }
        Ok(())
    }
    fn stmt(&self,s:&mut Stmt)->Result<(),Diagnostic>{
        match &mut s.kind{
            StmtKind::Declare(_,_,_,Some(e))|StmtKind::Assign(_,e)|StmtKind::Print(e)|StmtKind::Expr(e)|StmtKind::Return(e)=>self.expr(e)?,
            StmtKind::Declare(_,_,_,None)=>{},
            StmtKind::Block(stmts)=>{for s in stmts{self.stmt(s)?;}},
            StmtKind::If(e,yes,no)=>{self.expr(e)?;self.stmt(yes)?;if let Some(no)=no{self.stmt(no)?;}},
            StmtKind::While(e,body)=>{self.expr(e)?;self.stmt(body)?;},
            StmtKind::For(_,a,b,body)=>{self.expr(a)?;self.expr(b)?;self.stmt(body)?;},
            StmtKind::Loop(body)=>self.stmt(body)?,
            StmtKind::Break|StmtKind::Continue=>{},
            StmtKind::Import(_)|StmtKind::Function(..)|StmtKind::External(..)=>return Err(error(s.span,self.name,"declaration must be at module scope")),
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::{vm,parser::Value};
    struct Map(BTreeMap<String,String>,usize);
    impl ModuleResolver for Map{
        fn load(&mut self,n:&str)->Result<String,String>{self.1+=1;self.0.get(n).cloned().ok_or_else(||"not found".into())}
    }
    fn resolver(s:&[(&str,&str)])->Map{Map(s.iter().map(|(n,v)|(n.to_string(),v.to_string())).collect(),0)}
    #[test]fn linked_source_limits_apply_across_module_bodies(){
        let entry="import lib; print(lib.f());";
        let mut r=resolver(&[("lib","fn f()->int = 42;")]);
        let p=compile(entry,&mut r,Limits::default()).unwrap();
        let exact=bytecode::VerifyLimits{instructions:p.instruction_count(),slots:p.max_slots(),stack:p.max_stack()};
        let mut r=resolver(&[("lib","fn f()->int = 42;")]);
        let (q,_)=compile_with_sources_and_limits("main.ogm",entry,&mut r,Limits::default(),exact).unwrap();
        assert_eq!(vm::execute(&q,100).unwrap().output,vec![Value::Int(42)]);
        let mut r=resolver(&[("lib","fn f()->int = 42;")]);
        let e=compile_with_sources_and_limits("main.ogm",entry,&mut r,Limits::default(),bytecode::VerifyLimits{instructions:exact.instructions-1,..exact}).unwrap_err();
        assert!(e.message.contains("lib:1:"));assert!(e.message.contains("instruction count"));
    }
    #[test]fn transitive_namespaces_and_deduplication(){
        let mut r=resolver(&[("math","import helper; fn twice(n: int) -> int {return helper.inc(n)+inc(n);} fn inc(n: int) -> int {return n;}"),("helper","fn inc(n: int) -> int {return n+1;}")]);
        let p=compile("import math; import helper; fn inc(n: int) -> int {return 100;} print(math.twice(3)); print(helper.inc(3)); print(inc(3));",&mut r,Limits::default()).unwrap();
        assert_eq!(r.1,2);
        assert_eq!(vm::execute(&p,1000).unwrap().output,vec![Value::Int(7),Value::Int(4),Value::Int(100)]);
        let p2=compile("import math; import helper; fn inc(n: int) -> int {return 100;} print(math.twice(3)); print(helper.inc(3)); print(inc(3));",&mut r,Limits::default()).unwrap();
        assert_eq!(bytecode::codec::encode(&p).unwrap(),bytecode::codec::encode(&p2).unwrap());
    }
    #[test]fn linked_diagnostics_identify_the_original_source(){
        let entry="import lib;\nprint(lib.bad());";
        let mut r=resolver(&[("lib","\nfn bad()->int = unknown;")]);
        let e=compile_with_sources("main.ogm",entry,&mut r,Limits::default()).unwrap_err();
        assert!(e.message.contains("lib:2:17:"),"{}",e.message);
        let mut r=resolver(&[("lib","\nfn bad()->int = @;")]);
        let e=compile_with_sources("main.ogm",entry,&mut r,Limits::default()).unwrap_err();
        assert!(e.message.contains("lib:2:17:"),"{}",e.message);
        let mut r=resolver(&[("lib","\nimport missing;\nfn bad()->int = 1;")]);
        let e=compile_with_sources("main.ogm",entry,&mut r,Limits::default()).unwrap_err();
        assert!(e.message.contains("lib:2:1:"),"{}",e.message);
        let mut r=resolver(&[("lib","\nfn bad()->int = 1 / 0;")]);
        let (p,map)=compile_with_sources("main.ogm",entry,&mut r,Limits::default()).unwrap();
        let e=vm::execute(&p,1000).unwrap_err();
        let loc=map.locate(e.span).unwrap();
        assert_eq!((loc.source,loc.line,loc.byte_column),("lib",2,17));
        assert!(map.annotate(e).message.contains("lib:2:17:"));
        let p2=crate::optimizer::optimize_default(&p,bytecode::VerifyLimits::default()).unwrap();
        let e=vm::execute(&p2,1000).unwrap_err();
        assert_eq!(map.locate(e.span).unwrap().source,"lib");
        let bytes=bytecode::codec::encode(&p2).unwrap();
        assert_eq!(bytes[5],5);
        let restored=bytecode::codec::decode(&bytes,bytecode::VerifyLimits::default()).unwrap();
        assert_eq!(bytecode::codec::encode(&restored).unwrap(),bytes);
        let e=vm::execute(&restored,1000).unwrap_err();
        assert!(restored.source_map().unwrap().annotate(e).message.contains("lib:2:17:"));
        for n in 0..bytes.len(){assert!(bytecode::codec::decode(&bytes[..n],bytecode::VerifyLimits::default()).is_err());}
        let old=bytecode::codec::encode(&crate::compile("print(1)").unwrap()).unwrap();
        assert_eq!(old[5],4);
        assert!(bytecode::codec::decode(&old,bytecode::VerifyLimits::default()).unwrap().source_map().is_none());
    }
    #[test]fn cached_imports_still_count_toward_longest_path(){
        let mut r=resolver(&[("a","import c;"),("b","import a;"),("c","fn f() -> int = 1")]);
        let limit=Limits{depth:2,..Limits::default()};
        let err=compile("import a; import b;",&mut r,limit).err().expect("depth limit");
        assert!(err.message.contains("depth limit"),"{}",err.message);
        let mut r=resolver(&[("a","import c;"),("b","import a;"),("c","fn f() -> int = 1")]);
        assert!(compile("import a; import b;",&mut r,Limits{depth:3,..Limits::default()}).is_ok());
        assert_eq!(r.1,3);
        // Direct cache hits must also reject depth beyond the limit.
        let mut r=resolver(&[("a",""),("b","import a;")]);
        assert!(compile("import a; import b;",&mut r,Limits{depth:1,..Limits::default()}).is_err());
    }
    #[test]fn rejects_cycles_missing_and_unauthorized_calls(){
        let mut r=resolver(&[("a","import b;"),("b","import a;"),("lib","fn f() -> int {return 1;}"),("bad","print(1);")]);
        for s in ["import a;","import missing;","import lib; print(lib.missing());","print(lib.f());","import bad;","import lib; import lib;","{import lib;}"]{
            assert!(compile(s,&mut r,Limits::default()).is_err(),"{s}");
        }
        assert!(compile("import lib;",&mut r,Limits{modules:0,..Limits::default()}).is_err());
    }
}

#[cfg(test)]
mod admission_tests{
    use super::*;
    #[test]fn namespace_expansion_is_rejected_before_loading_more_modules(){
        struct Resolver{calls:usize}
        impl ModuleResolver for Resolver{
            fn load(&mut self,name:&str)->Result<String,String>{
                self.calls+=1;
                if name.starts_with('a'){
                    Ok(format!("fn f()->int=0; fn g()->int {{ {} return 0; }}","f();".repeat(140_000)))
                }else{Err("unexpected later module".into())}
            }
        }
        let entry=format!("import {}; import z;","a".repeat(128));
        let mut resolver=Resolver{calls:0};
        let e=compile(&entry,&mut resolver,Limits::default()).unwrap_err();
        assert!(e.message.contains("AST text budget exceeded"),"{}",e.message);
        assert_eq!(resolver.calls,1);
    }
}
