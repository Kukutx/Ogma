//! Versioned little-endian module encoding. Decoding always re-verifies bytecode.
use super::{Body, Instruction, Located, Op, Program, Type, Value, VerifyLimits, Diagnostic, Span, Backend};
pub const MAX_MODULE_BYTES:usize=32*1024*1024;
const MAGIC:&[u8;8]=b"OGMBC\x04\x00\x00";
const MAPPED_MAGIC:&[u8;8]=b"OGMBC\x05\x00\x00";
const NESTED_MAGIC:&[u8;8]=b"OGMBC\x06\x00\x00";
const NESTED_MAPPED_MAGIC:&[u8;8]=b"OGMBC\x07\x00\x00";
const MAX_NAME:usize=crate::MAX_BODY_NAME_BYTES;
// Per-decode caches are bounded independently of the artifact instruction count.
// Keys borrow the input, so distinct values do not require a second owned copy.
const MAX_SHARED_CONSTANTS:usize=4096;
fn err(message:&str)->Diagnostic {Diagnostic::new(Span{start:0,end:0},message)}
fn u32_value(v:usize)->Result<u32,Diagnostic>{u32::try_from(v).map_err(|_|err("module field exceeds u32"))}
fn put(out:&mut Vec<u8>,v:usize)->Result<(),Diagnostic>{out.extend_from_slice(&u32_value(v)?.to_le_bytes());Ok(())}
fn type_code(t:Type)->u8{
    let (base,rank)=t.base_rank();
    use super::Scalar::*;
    rank*16+match base{Int=>1,Float=>2,Bool=>3,Char=>4,String=>5}
}
fn decode_type(t:u8,nested:bool)->Result<Type,Diagnostic>{
    use super::Scalar::*;
    let base=match t&15{1=>Int,2=>Float,3=>Bool,4=>Char,5=>String,_=>return Err(err("unknown type code"))};
    let rank=t>>4;
    if rank>1&&!nested{return Err(err("nested array type requires newer module version"));}
    Type::from_rank(base,rank).ok_or_else(||err("unknown type code"))
}
fn needs_nested(program:&Program)->bool{
    let nested=|t:Type|t.base_rank().1>1;
    program.bodies().iter().any(|b|
        b.params.iter().copied().any(nested)||b.result.is_some_and(nested)||
        b.code.iter().any(|loc|match &loc.instruction{
            Instruction::MakeNestedArray(..)=>true,
            Instruction::HostCall(sig)=>sig.params.iter().copied().any(nested)||nested(sig.result),
            _=>false,
        }))
}
fn op_code(o:Op)->u64{match o{Op::Add=>1,Op::Sub=>2,Op::Mul=>3,Op::Div=>4,Op::Rem=>5,Op::Eq=>6,Op::Ne=>7,Op::Lt=>8,Op::Le=>9,Op::Gt=>10,Op::Ge=>11,Op::And=>12,Op::Or=>13,Op::Neg=>14,Op::Not=>15}}
fn decode_op(o:u64)->Result<Op,Diagnostic>{Ok(match o{1=>Op::Add,2=>Op::Sub,3=>Op::Mul,4=>Op::Div,5=>Op::Rem,6=>Op::Eq,7=>Op::Ne,8=>Op::Lt,9=>Op::Le,10=>Op::Gt,11=>Op::Ge,12=>Op::And,13=>Op::Or,14=>Op::Neg,15=>Op::Not,_=>return Err(err("unknown operator"))})}
fn encode_instruction(i:Instruction)->Result<(u8,u64),Diagnostic>{
    use Instruction::*;
    Ok(match i{
        Push(Value::Int(v))=>(1,v as u64),Push(Value::Float(v))=>(2,v.to_bits()),Push(Value::Bool(v))=>(3,u64::from(v)),Push(Value::Char(v))=>(4,v as u64),Push(Value::String(v))=>(18,v.len() as u64),
        Load(v)=>(5,v as u64),Store(v)=>(6,v as u64),Promote=>(7,0),Unary(v)=>(8,op_code(v)),Binary(v)=>(9,op_code(v)),
        Jump(v)=>(10,v as u64),JumpFalse(v)=>(11,v as u64),Pop=>(12,0),Print=>(13,0),Call(v)=>(14,v as u64),Return=>(15,0),Trap=>(16,0),Halt=>(17,0),
        MakeArray(s,n)=>(19,((type_code(s.ty()) as u64)<<32)|u64::from(u32_value(n)?)),MakeNestedArray(t,n)=>(23,((type_code(t) as u64)<<32)|u64::from(u32_value(n)?)),Index=>(20,0),Length=>(21,0),HostCall(sig)=>(22,((sig.params.len() as u64)<<32)|sig.name.len() as u64),
        Push(Value::Array(_))=>return Err(err("array constants must use MakeArray")),
    })
}
fn decode_instruction(tag:u8,v:u64,nested:bool)->Result<Instruction,Diagnostic>{
    use Instruction::*;
    let index=||usize::try_from(v).map_err(|_|err("index exceeds platform size"));
    Ok(match tag{
        1=>Push(Value::Int(v as i64)),2=>Push(Value::Float(f64::from_bits(v))),
        3 if v<=1=>Push(Value::Bool(v==1)),4=>Push(Value::Char(u32::try_from(v).ok().and_then(char::from_u32).ok_or_else(||err("invalid character"))?)),
        5=>Load(index()?),6=>Store(index()?),7 if v==0=>Promote,8=>Unary(decode_op(v)?),9=>Binary(decode_op(v)?),
        10=>Jump(index()?),11=>JumpFalse(index()?),12 if v==0=>Pop,13 if v==0=>Print,14=>Call(index()?),15 if v==0=>Return,16 if v==0=>Trap,17 if v==0=>Halt,
        19=>{
            let ty=u8::try_from(v>>32).ok().and_then(|t|decode_type(t,nested).ok()).and_then(Type::scalar).ok_or_else(||err("invalid array element type"))?;
            let n=(v as u32) as usize;
            if n>super::MAX_ARRAY_ELEMENTS{return Err(err("array length limit exceeded"));}
            MakeArray(ty,n)
        }
        20 if v==0=>Index,21 if v==0=>Length,
        23 if nested=>{
            let ty=u8::try_from(v>>32).ok().and_then(|t|decode_type(t,true).ok())
                .filter(|t|t.array_element().is_some()&&Type::array_of(*t).is_some()).ok_or_else(||err("invalid nested array type"))?;
            let n=(v as u32) as usize;
            if n>super::MAX_ARRAY_ELEMENTS{return Err(err("array length limit exceeded"));}
            MakeNestedArray(ty,n)
        }
        _=>return Err(err("unknown opcode or invalid operand")),
    })
}
pub fn encode(program:&Program)->Result<Vec<u8>,Diagnostic>{
    let map=program.source_map();
    let map_size=map.map(|m|m.encoded_len()).transpose()?.unwrap_or(0);
    let mut size=12usize.checked_add(map_size).ok_or_else(||err("module size overflow"))?;
    for body in program.bodies(){
        if body.name.len()>MAX_NAME || body.params.len()>128{return Err(err("module metadata exceeds limit"));}
        size=size.checked_add(17).and_then(|n|n.checked_add(body.name.len())).and_then(|n|n.checked_add(body.params.len())).and_then(|n|n.checked_add(body.code.len().checked_mul(17)?)).ok_or_else(||err("module size overflow"))?;
        for loc in &body.code {
            if let Instruction::HostCall(sig)=&loc.instruction{size=size.checked_add(sig.name.len()+sig.params.len()+1).ok_or_else(||err("module size overflow"))?;}
            if let Instruction::Push(Value::String(s))=&loc.instruction {size=size.checked_add(s.len()).ok_or_else(||err("module size overflow"))?;}
        }
        if size>MAX_MODULE_BYTES{return Err(err("module size limit exceeded"));}
    }
    let mut out=Vec::with_capacity(size);
    out.extend_from_slice(match(needs_nested(program),map.is_some()){
        (false,false)=>MAGIC,(false,true)=>MAPPED_MAGIC,(true,false)=>NESTED_MAGIC,(true,true)=>NESTED_MAPPED_MAGIC,
    });put(&mut out,program.bodies().len())?;
    for body in program.bodies(){
        put(&mut out,body.name.len())?;out.extend_from_slice(body.name.as_bytes());
        put(&mut out,body.params.len())?;out.extend(body.params.iter().copied().map(type_code));
        out.push(body.result.map_or(0,type_code));put(&mut out,body.slots)?;put(&mut out,body.code.len())?;
        for loc in &body.code{
            if loc.span.start>loc.span.end{return Err(err("invalid source span"));}
            let (tag,v)=encode_instruction(loc.instruction.clone())?;
            out.push(tag);out.extend_from_slice(&v.to_le_bytes());put(&mut out,loc.span.start)?;put(&mut out,loc.span.end)?;
            if let Instruction::Push(Value::String(s))=&loc.instruction{out.extend_from_slice(s.as_bytes());}
            if let Instruction::HostCall(sig)=&loc.instruction{out.extend_from_slice(sig.name.as_bytes());out.extend(sig.params.iter().copied().map(type_code));out.push(type_code(sig.result));}
        }
    }
    if let Some(map)=map{map.encode_into(&mut out)?;}
    Ok(out)
}
struct Reader<'a>{bytes:&'a[u8],pos:usize}
impl<'a> Reader<'a>{
    fn take(&mut self,n:usize)->Result<&'a[u8],Diagnostic>{
        let end=self.pos.checked_add(n).ok_or_else(||err("module length overflow"))?;
        let b=self.bytes.get(self.pos..end).ok_or_else(||err("truncated module"))?;self.pos=end;Ok(b)
    }
    fn byte(&mut self)->Result<u8,Diagnostic>{Ok(self.take(1)?[0])}
    fn u32(&mut self)->Result<usize,Diagnostic>{Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)}
    fn u64(&mut self)->Result<u64,Diagnostic>{Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))}
}
const MAX_DECODE_WORK:usize=MAX_MODULE_BYTES+super::verify::MAX_WORK;
pub fn decode(bytes:&[u8],limits:VerifyLimits)->Result<Program,Diagnostic>{
    let mut work=MAX_DECODE_WORK;
    decode_with_remaining(bytes,limits,&mut work)
}
/// Charge the artifact's encoded size before decoding, then share the
/// remaining allowance with full module verification. The existing byte
/// and verifier ceilings still apply independently.
pub fn decode_with_remaining(bytes:&[u8],limits:VerifyLimits,remaining:&mut usize)->Result<Program,Diagnostic>{
    let allowance=(*remaining).min(MAX_DECODE_WORK);
    let mut work=allowance;
    let result=decode_impl(bytes,limits,&mut work);
    *remaining-=allowance-work;
    result
}
fn decode_impl(bytes:&[u8],limits:VerifyLimits,work:&mut usize)->Result<Program,Diagnostic>{
    if bytes.len()>MAX_MODULE_BYTES{return Err(err("module size limit exceeded"));}
    *work=work.checked_sub(bytes.len()).ok_or_else(||err("module decode work limit exceeded"))?;
    let mut r=Reader{bytes,pos:0};
    let magic=r.take(8)?;
    let mapped=magic==MAPPED_MAGIC||magic==NESTED_MAPPED_MAGIC;
    let nested=magic==NESTED_MAGIC||magic==NESTED_MAPPED_MAGIC;
    if !mapped&&!nested&&magic!=MAGIC{return Err(err("invalid module magic or version"));}
    let count=r.u32()?;
    if !(1..=crate::MAX_MODULE_BODIES).contains(&count){return Err(err("invalid body count"));}
    use std::{collections::HashMap,sync::Arc};
    let mut strings:HashMap<&str,Arc<str>>=HashMap::new();
    let mut signatures:HashMap<&str,Arc<super::HostSignature>>=HashMap::new();
    let mut bodies=Vec::with_capacity(count);
    let mut total=0usize;
    let mut string_bytes=0usize;
    let mut host_bytes=0usize;
    for index in 0..count{
        let n=r.u32()?;if n==0||n>MAX_NAME{return Err(err("name limit exceeded"));}
        let name=std::str::from_utf8(r.take(n)?).map_err(|_|err("invalid UTF-8 name"))?.to_owned();
        let n=r.u32()?;if n>128{return Err(err("parameter limit exceeded"));}
        let params=r.take(n)?.iter().map(|t|decode_type(*t,nested)).collect::<Result<Vec<_>,_>>()?;
        let result=match r.byte()?{0=>None,t=>Some(decode_type(t,nested)?)};
        let slots=r.u32()?;if slots>limits.slots{return Err(err("slot limit exceeded"));}
        if (index==0&&(result.is_some()||!params.is_empty()))||(index!=0&&result.is_none()){
            return Err(err("invalid body signature"));
        }
        if params.len()>slots{return Err(err("parameter slots exceed body capacity"));}
        let n=r.u32()?;
        total=total.checked_add(n).ok_or_else(||err("instruction count overflow"))?;
        if n==0 || total>limits.instructions || n>r.bytes.len().saturating_sub(r.pos)/17{return Err(err("invalid instruction count"));}
        let mut code=Vec::new();
        code.try_reserve_exact(n).map_err(|_|err("instruction storage capacity exceeded"))?;
        for _ in 0..n{
            let tag=r.byte()?;let payload=r.u64()?;
            let start=r.u32()?;let end=r.u32()?;
            if start>end{return Err(err("invalid source span"));}
            let instruction=if tag==18 {
                let len=usize::try_from(payload).map_err(|_|err("invalid string length"))?;
                string_bytes=string_bytes.checked_add(len).ok_or_else(||err("string constant size overflow"))?;
                if len>super::MAX_STRING_BYTES || string_bytes>super::MAX_MODULE_STRING_BYTES{return Err(err("string constant limit exceeded"));}
                let s=std::str::from_utf8(r.take(len)?).map_err(|_|err("invalid UTF-8 string"))?;
                let value=if let Some(value)=strings.get(s){Arc::clone(value)}else{
                    let value:Arc<str>=s.into();
                    if strings.len()<MAX_SHARED_CONSTANTS{strings.insert(s,Arc::clone(&value));}
                    value
                };
                Instruction::Push(Value::String(value))
            }else if tag==22{
                let len=(payload as u32) as usize;let count=(payload>>32) as usize;
                if len==0||len>256||count>128{return Err(err("invalid host signature size"));}
                host_bytes=host_bytes.checked_add(len+count+1).filter(|n|*n<=super::MAX_MODULE_HOST_BYTES).ok_or_else(||err("host signature budget exceeded"))?;
                let name=std::str::from_utf8(r.take(len)?).map_err(|_|err("invalid host name"))?;
                let params=r.take(count)?.iter().map(|t|decode_type(*t,nested)).collect::<Result<Vec<_>,_>>()?;
                let result=decode_type(r.byte()?,nested)?;
                let sig=if let Some(sig)=signatures.get(name){
                    if sig.params!=params||sig.result!=result{return Err(err("conflicting host signatures"));}
                    Arc::clone(sig)
                }else{
                    let sig=super::HostSignature{name:name.to_owned(),params,result};
                    if !sig.valid(){return Err(err("invalid host signature"));}
                    let sig=Arc::new(sig);
                    if signatures.len()<MAX_SHARED_CONSTANTS{signatures.insert(name,Arc::clone(&sig));}
                    sig
                };
                Instruction::HostCall(sig)
            }else{decode_instruction(tag,payload,nested)?};
            code.push(Located{instruction,span:Span{start,end}});
        }
        bodies.push(Body{name,params,result,code,slots});
    }
    if mapped{
        let map=ogma_diagnostics::source_map::SourceMap::decode(&bytes[r.pos..])?;
        Program::module_with_remaining(bodies,limits,work)?.with_source_map_with_remaining(map,work)
    }else{
        if r.pos!=bytes.len(){return Err(err("trailing module bytes"));}
        Program::module_with_remaining(bodies,limits,work)
    }
}
pub struct BinaryBackend;
impl Backend for BinaryBackend{
    type Output=Vec<u8>;type Error=Diagnostic;
    fn emit(&self,program:&Program)->Result<Vec<u8>,Diagnostic>{encode(program)}
}


#[cfg(test)]
mod shared_tests{
    use super::*;
    use std::sync::Arc;
    #[test]fn mapped_decode_includes_span_validation_in_shared_budget(){
        let limits=VerifyLimits::default();
        let mut map=ogma_diagnostics::source_map::SourceMap::default();map.add("main","x").unwrap();
        let p=Program::new(vec![Located{instruction:Instruction::Halt,span:Span{start:0,end:1}}],0,limits).unwrap().with_source_map(map).unwrap();
        let bytes=encode(&p).unwrap();
        let mut work=1024;
        assert!(decode_with_remaining(&bytes,limits,&mut work).is_ok());
        let cost=1024-work;
        let mut exact=cost;
        assert!(decode_with_remaining(&bytes,limits,&mut exact).is_ok());assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(decode_with_remaining(&bytes,limits,&mut short).unwrap_err().message.contains("source map validation work"));
    }
    #[test]fn decode_and_verification_share_exact_remaining_budget(){
        let span=Span{start:0,end:0};
        let limits=VerifyLimits::default();
        let p=Program::new(vec![Located{instruction:Instruction::Halt,span}],0,limits).unwrap();
        let bytes=encode(&p).unwrap();
        let mut short=bytes.len()-1;
        assert!(decode_with_remaining(&bytes,limits,&mut short).unwrap_err().message.contains("decode work"));
        assert_eq!(short,bytes.len()-1);
        let mut work=1024;
        assert_eq!(encode(&decode_with_remaining(&bytes,limits,&mut work).unwrap()).unwrap(),bytes);
        let cost=1024-work;assert!(cost>bytes.len());
        let mut exact=cost*2;
        for _ in 0..2{assert!(decode_with_remaining(&bytes,limits,&mut exact).is_ok());}
        assert_eq!(exact,0);
        let mut one_short=cost-1;
        assert!(decode_with_remaining(&bytes,limits,&mut one_short).is_err());
        let mut bad=bytes;
        // First body name starts at 16; the result type follows its
        // bytes and four-byte parameter count.
        let name=u32::from_le_bytes(bad[12..16].try_into().unwrap()) as usize;
        bad[20+name]=1;
        assert!(decode(&bad,limits).unwrap_err().message.contains("invalid body signature"));
    }
    #[test]fn repeated_strings_and_signatures_share_backing_across_bodies(){
        let span=Span{start:0,end:0};
        let loc=|instruction|Located{instruction,span};
        let signature=||Arc::new(super::super::HostSignature{name:"echo".into(),params:vec![Type::String],result:Type::String});
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![
                loc(Instruction::Push(Value::String("shared".into()))),loc(Instruction::HostCall(signature())),loc(Instruction::Pop),
                loc(Instruction::Call(1)),loc(Instruction::Pop),loc(Instruction::Halt)]},
            Body{name:"f".into(),params:vec![],result:Some(Type::String),slots:0,code:vec![
                loc(Instruction::Push(Value::String("shared".into()))),loc(Instruction::HostCall(signature())),loc(Instruction::Return)]},
        ],VerifyLimits::default()).unwrap();
        let bytes=encode(&p).unwrap();let q=decode(&bytes,VerifyLimits::default()).unwrap();
        let (Instruction::Push(Value::String(a)),Instruction::Push(Value::String(b)))=
            (&q.bodies()[0].code[0].instruction,&q.bodies()[1].code[0].instruction)else{panic!("expected strings")};
        let (Instruction::HostCall(x),Instruction::HostCall(y))=
            (&q.bodies()[0].code[1].instruction,&q.bodies()[1].code[1].instruction)else{panic!("expected calls")};
        assert!(Arc::ptr_eq(a,b));assert!(Arc::ptr_eq(x,y));
        assert_eq!(encode(&q).unwrap(),bytes);
        let mut bad=bytes;let at=bad.windows(4).rposition(|w|w==b"echo").unwrap();
        bad[at+5]=1; // second result becomes int, conflicting with first
        assert!(decode(&bad,VerifyLimits::default()).is_err());
    }
    #[test]fn cache_capacity_does_not_limit_valid_distinct_constants(){
        let span=Span{start:0,end:0};
        let mut code=Vec::new();
        for n in 0..MAX_SHARED_CONSTANTS+2{
            code.push(Located{instruction:Instruction::Push(Value::String(format!("value-{n}").into())),span});
            code.push(Located{instruction:Instruction::Pop,span});
        }
        code.push(Located{instruction:Instruction::Halt,span});
        let p=Program::new(code,0,VerifyLimits::default()).unwrap();
        let bytes=encode(&p).unwrap();
        assert_eq!(encode(&decode(&bytes,VerifyLimits::default()).unwrap()).unwrap(),bytes);
    }
}
