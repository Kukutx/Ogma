//! Explicit capabilities. A registered signature must match the bytecode exactly.
use veyra_bytecode::{HostSignature,Value,MAX_STRING_BYTES};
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
}
impl Host for Registry<'_>{
    fn call(&mut self,signature:&HostSignature,args:&[Value])->Result<Value,String>{
        let (expected,callback)=self.entries.get_mut(&signature.name).ok_or("host capability not registered")?;
        if expected!=signature||args.len()!=expected.params.len()||args.iter().zip(&expected.params).any(|(v,t)|v.ty()!=*t){
            return Err("host signature mismatch".into());
        }
        callback(args)
    }
}
/// Validate the supported value model before allowing data into the VM.
/// Returns logical byte/element costs; host allocations themselves are external.
pub(crate) fn cost(value:&Value)->Result<(usize,usize),&'static str>{
    match value{
        Value::Float(x) if !x.is_finite()=>Err("non-finite host result"),
        Value::String(s) if s.len()>MAX_STRING_BYTES=>Err("host string too large"),
        Value::String(s)=>Ok((s.len(),0)),
        Value::Array(a)=>{
            let mut bytes=0usize;
            for v in a.values(){bytes=bytes.checked_add(cost(v)?.0).ok_or("host result size overflow")?;}
            Ok((bytes,a.values().len()))
        }
        _=>Ok((0,0)),
    }
}
