//! Explicit capabilities. A registered signature must match the bytecode exactly.
use ogma_bytecode::{HostSignature,Value,MAX_STRING_BYTES,Program,Instruction,link};
use ogma_diagnostics::{Diagnostic,Span};
use crate::{Session,Limits,OutputSink};
use std::collections::BTreeMap;
pub trait Host{
    fn call(&mut self,signature:&HostSignature,args:&[Value])->Result<Value,String>;
}
pub struct Deny;
impl Host for Deny{
    fn call(&mut self,_:&HostSignature,_:&[Value])->Result<Value,String>{Err("host capability not registered".into())}
}
type Callback<'a>=Box<dyn FnMut(&[Value])->Result<Value,String>+'a>;
pub struct Registry<'a>{entries:BTreeMap<String,(HostSignature,Callback<'a>)>}
impl Default for Registry<'_>{fn default()->Self{Self::new()}}
impl<'a> Registry<'a>{
    pub fn new()->Self{Self{entries:BTreeMap::new()}}
    pub fn register(&mut self,signature:HostSignature,callback:impl FnMut(&[Value])->Result<Value,String>+'a)->Result<(),String>{
        if !signature.valid()||self.entries.contains_key(&signature.name){return Err("invalid or duplicate host capability".into());}
        if self.entries.len()>=4096{return Err("host registry capacity exceeded".into());}
        self.entries.insert(signature.name.clone(),(signature,Box::new(callback)));Ok(())
    }
    /// Validate every structural host dependency before execution. This
    /// does not call callbacks and does not grant any new capability.
    pub fn validate(&self,program:&Program,roots:&[usize])->Result<(),Diagnostic>{
        let mut work=128*1024*1024;
        self.validate_with_remaining(program,roots,&mut work)
    }
    /// Share capability admission with other verification operations.
    /// No host callback is invoked even when admission fails.
    pub fn validate_with_remaining(&self,program:&Program,roots:&[usize],work:&mut usize)->Result<(),Diagnostic>{
        let required=link::dependencies_with_remaining(program,roots,work)?;
        let exhausted=||Diagnostic::new(Span{start:0,end:0},"host validation work limit exceeded");
        for sig in &required.hosts{
            *work=work.checked_sub(sig.name.len()+sig.params.len()+1).ok_or_else(exhausted)?;
            let reason=match self.entries.get(&sig.name){
                None=>"host capability not registered",
                Some((expected,_)) if expected!=sig.as_ref()=>"host signature mismatch",
                _=>continue,
            };
            // Diagnose the first missing/mismatched capability in sorted
            // order without an uncharged rescan of retained instructions.
            let mut span=Span{start:0,end:0};
            for &id in &required.bodies{
                let code=&program.bodies()[id].code;
                *work=work.checked_sub(code.len()).ok_or_else(exhausted)?;
                if let Some(loc)=code.iter().find(|loc|matches!(&loc.instruction,Instruction::HostCall(s) if s.name==sig.name)){
                    span=loc.span;break;
                }
            }
            let diagnostic=Diagnostic::new(span,format!("{reason}: {}",sig.name));
            return Err(match program.source_map(){Some(map)=>map.annotate(diagnostic),None=>diagnostic});
        }
        Ok(())
    }
    /// Prepare a session only after its complete structural dependency
    /// closure is registered. The mutable borrow freezes registry changes
    /// until the returned session is dropped.
    pub fn prepare<'p,'h,S:OutputSink+?Sized>(&'h mut self,program:&'p Program,limits:Limits,sink:&'h mut S)->Result<Session<'p,'h,S,Self>,Diagnostic>{
        self.validate(program,&[0])?;
        Session::new(program,limits,sink,self)
    }
    /// Prepare a directly invoked function; module entry is not a root.
    pub fn prepare_function<'p,'h,S:OutputSink+?Sized>(&'h mut self,program:&'p Program,body:usize,args:&[Value],limits:Limits,sink:&'h mut S)->Result<Session<'p,'h,S,Self>,Diagnostic>{
        if program.bodies().get(body).is_none_or(|b|b.result.is_none()){
            return Err(Diagnostic::new(Span{start:0,end:0},"invalid function body"));
        }
        self.validate(program,&[body])?;
        Session::invoke(program,body,args,limits,sink,self)
    }
}
impl Host for Registry<'_>{
    fn call(&mut self,signature:&HostSignature,args:&[Value])->Result<Value,String>{
        let (expected,callback)=self.entries.get_mut(&signature.name).ok_or("host capability not registered")?;
        if expected!=signature||args.len()!=expected.params.len()||args.iter().zip(&expected.params).any(|(v,t)|v.ty()!=*t){
            return Err("host signature mismatch".into());
        }
        // Registry is also a public Host implementation and can be called
        // without Session. Enforce the same value contract at this boundary.
        for value in args{cost(value)?;}
        let result=callback(args)?;
        if result.ty()!=signature.result{return Err("host return type mismatch".into());}
        cost(&result)?;
        Ok(result)
    }
}
/// Validate the supported value model before allowing data into the VM.
/// Returns logical byte/element costs; host allocations themselves are external.
pub(crate) fn cost(value:&Value)->Result<(usize,usize),&'static str>{
    match value{
        Value::Float(x) if !x.is_finite()=>Err("non-finite host result"),
        Value::String(s) if s.len()>MAX_STRING_BYTES=>Err("host string too large"),
        Value::String(s)=>Ok((s.len(),0)),
        // Array construction validates elements and caches the
        // logical byte total. The immutable backing cannot invalidate it.
        Value::Array(a)=>Ok((a.string_bytes(),a.logical_elements())),
        _=>Ok((0,0)),
    }
}


#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::Type;
    #[test]fn registry_validation_charges_dependency_and_signature_work_without_callbacks(){
        use ogma_bytecode::{Located,VerifyLimits};
        let sig=HostSignature{name:"produce".into(),params:vec![],result:Type::Int};
        let p=Program::new(vec![Instruction::HostCall(std::sync::Arc::new(sig.clone())),Instruction::Pop,Instruction::Halt]
            .into_iter().map(|instruction|Located{instruction,span:Span{start:1,end:2}}).collect(),0,VerifyLimits::default()).unwrap();
        let mut registry=Registry::new();
        registry.register(sig,|_|panic!("validation must not call host")).unwrap();
        let mut work=1024;
        registry.validate_with_remaining(&p,&[0],&mut work).unwrap();
        let cost=1024-work;
        let mut exact=cost;
        registry.validate_with_remaining(&p,&[0],&mut exact).unwrap();assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(registry.validate_with_remaining(&p,&[0],&mut short).unwrap_err().message.contains("host validation work"));
        let missing=Registry::new();
        let mut short=cost;
        assert!(missing.validate_with_remaining(&p,&[0],&mut short).unwrap_err().message.contains("host validation work"));
        let mut enough=cost+3;
        let e=missing.validate_with_remaining(&p,&[0],&mut enough).unwrap_err();
        assert!(e.message.contains("host capability not registered"));assert_eq!(e.span,Span{start:1,end:2});
    }
    #[test]fn registry_checks_direct_arguments_before_invoking_callback(){
        let sig=HostSignature{name:"identity".into(),params:vec![Type::Float],result:Type::Float};
        let mut calls=0;
        let mut registry=Registry::new();
        registry.register(sig.clone(),|args|{calls+=1;Ok(args[0].clone())}).unwrap();
        for n in [f64::NAN,f64::INFINITY,f64::NEG_INFINITY]{
            assert!(registry.call(&sig,&[Value::Float(n)]).is_err());
        }
        assert!(registry.call(&sig,&[Value::Int(1)]).is_err());
        assert_eq!(registry.call(&sig,&[Value::Float(1.5)]),Ok(Value::Float(1.5)));
        drop(registry);assert_eq!(calls,1);
        let sig=HostSignature{name:"text".into(),params:vec![Type::String],result:Type::String};
        let mut registry=Registry::new();
        registry.register(sig.clone(),|_|panic!("invalid argument must not call host")).unwrap();
        assert!(registry.call(&sig,&[Value::String("x".repeat(MAX_STRING_BYTES+1).into())]).is_err());
    }
    #[test]fn registry_rejects_invalid_direct_results(){
        for value in [Value::Bool(true),Value::Float(f64::NAN),Value::Float(f64::INFINITY)]{
            let sig=HostSignature{name:"produce".into(),params:vec![],result:Type::Float};
            let mut registry=Registry::new();
            registry.register(sig.clone(),move |_|Ok(value.clone())).unwrap();
            assert!(registry.call(&sig,&[]).is_err());
        }
        let sig=HostSignature{name:"produce".into(),params:vec![],result:Type::String};
        let mut registry=Registry::new();
        registry.register(sig.clone(),|_|Ok(Value::String("x".repeat(MAX_STRING_BYTES+1).into()))).unwrap();
        assert!(registry.call(&sig,&[]).is_err());
    }
}
