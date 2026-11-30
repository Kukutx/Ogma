//! Shared checked scalar semantics. Used by execution and optimization.
use crate::{Op, Value};
pub fn promote(v:Value)->Result<Value,&'static str>{
    match v{Value::Int(n)=>Ok(Value::Float(n as f64)),_=>Err("invalid promotion")}
}
pub fn unary(op:Op,v:Value)->Result<Value,&'static str>{
    Ok(match (op,v){
        (Op::Neg,Value::Int(n))=>Value::Int(n.checked_neg().ok_or("integer overflow")?),
        (Op::Neg,Value::Float(n)) if n.is_finite()=>Value::Float(-n),
        (Op::Neg,Value::Float(_))=>return Err("non-finite operand"),
        (Op::Not,Value::Bool(b))=>Value::Bool(!b),
        _=>return Err("invalid unary operand"),
    })
}
// Compare without rounding the integer to f64. Finite f64 values below
// 2^63 and at least -2^63 can be truncated to i64 exactly in range.
fn compare_int_float(integer:i64,float:f64)->Result<core::cmp::Ordering,&'static str>{
    use core::cmp::Ordering::*;
    if !float.is_finite(){return Err("non-finite operand");}
    if float>=9223372036854775808.0{return Ok(Less);}
    if float< -9223372036854775808.0{return Ok(Greater);}
    let truncated=float.trunc();
    Ok(match integer.cmp(&(truncated as i64)){
        Equal if float>truncated=>Less,
        Equal if float<truncated=>Greater,
        order=>order,
    })
}
pub fn binary(op: Op, a: Value, b: Value) -> Result<Value, &'static str> {
    use Value::*;
    use Op::*;
    // The evaluator is public: callers are not necessarily executing a
    // verified Program. Enforce the scalar value invariants here as well.
    if matches!(&a,Float(n) if !n.is_finite())||matches!(&b,Float(n) if !n.is_finite()){
        return Err("non-finite operand");
    }
    if matches!(&a,String(s) if s.len()>crate::MAX_STRING_BYTES)||matches!(&b,String(s) if s.len()>crate::MAX_STRING_BYTES){
        return Err("string size limit exceeded");
    }
    if let (Int(x), Int(y)) = (&a, &b) {
        let (x,y)=(*x,*y);
        return Ok(match op {
            Add => Int(x.checked_add(y).ok_or("integer overflow")?),
            Sub => Int(x.checked_sub(y).ok_or("integer overflow")?),
            Mul => Int(x.checked_mul(y).ok_or("integer overflow")?),
            Div | Rem if y == 0 => return Err("division by zero"),
            Div => Int(x.checked_div(y).ok_or("integer overflow")?),
            Rem => Int(x.checked_rem(y).ok_or("integer overflow")?),
            Eq => Bool(x == y), Ne => Bool(x != y), Lt => Bool(x < y), Le => Bool(x <= y), Gt => Bool(x > y), Ge => Bool(x >= y),
            _ => return Err("invalid integer operation"),
        });
    }
    if matches!(op,Eq|Ne|Lt|Le|Gt|Ge){
        let mixed=match (&a,&b){
            (Int(i),Float(f))=>Some(compare_int_float(*i,*f)?),
            (Float(f),Int(i))=>Some(compare_int_float(*i,*f)?.reverse()),
            _=>None,
        };
        if let Some(order)=mixed{
            return Ok(Bool(match op{
                Eq=>order.is_eq(),Ne=>!order.is_eq(),Lt=>order.is_lt(),Le=>!order.is_gt(),
                Gt=>order.is_gt(),Ge=>!order.is_lt(),_=>unreachable!(),
            }));
        }
    }
    let num = |v:&Value| match v { Int(x) => Some(*x as f64), Float(x) => Some(*x), _ => None };
    if let (Some(x), Some(y)) = (num(&a), num(&b)) {
        let value = match op {
            Eq => return Ok(Bool(x == y)), Ne => return Ok(Bool(x != y)),
            Lt => return Ok(Bool(x < y)), Le => return Ok(Bool(x <= y)), Gt => return Ok(Bool(x > y)), Ge => return Ok(Bool(x >= y)),
            Div | Rem if y == 0.0 => return Err("division by zero"),
            Add => x + y, Sub => x - y, Mul => x * y, Div => x / y, Rem => x % y,
            _ => return Err("invalid numeric operation"),
        };
        return if value.is_finite() { Ok(Float(value)) } else { Err("non-finite arithmetic result") };
    }
    if let (String(x),String(y))=(&a,&b) {
        if op==Add {
            let len=x.len().checked_add(y.len()).filter(|n|*n<=crate::MAX_STRING_BYTES).ok_or("string size limit exceeded")?;
            let mut s=std::string::String::with_capacity(len);s.push_str(x);s.push_str(y);return Ok(String(s.into()));
        }
    }
    // Do not fall back to Value::PartialEq: it includes recursive arrays,
    // which the language's operator signatures explicitly reject.
    match (op,a,b) {
        (Eq,Bool(x),Bool(y))=>Ok(Bool(x==y)),
        (Ne,Bool(x),Bool(y))=>Ok(Bool(x!=y)),
        (And,Bool(x),Bool(y))=>Ok(Bool(x&&y)),
        (Or,Bool(x),Bool(y))=>Ok(Bool(x||y)),
        (Eq,Char(x),Char(y))=>Ok(Bool(x==y)),
        (Ne,Char(x),Char(y))=>Ok(Bool(x!=y)),
        (Eq,String(x),String(y))=>Ok(Bool(x==y)),
        (Ne,String(x),String(y))=>Ok(Bool(x!=y)),
        _=>Err("invalid binary operands"),
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::{types,Scalar};
    #[test]fn evaluator_agrees_with_operator_signatures(){
        use Value::*;use Op::*;
        let values=[Int(2),Float(2.5),Bool(true),Char('x'),String("x".into()),
            Array(crate::Array::new(Scalar::Int,vec![Int(2)]).unwrap())];
        for a in &values{
            for b in &values{
                for op in [Add,Sub,Mul,Div,Rem,Eq,Ne,Lt,Le,Gt,Ge,And,Or,Neg,Not]{
                    assert_eq!(binary(op,a.clone(),b.clone()).ok().map(|v|v.ty()),types::binary(op,a.ty(),b.ty()),"{op:?} {a:?} {b:?}");
                }
            }
            for op in [Neg,Not,Add]{
                assert_eq!(unary(op,a.clone()).ok().map(|v|v.ty()),types::unary(op,a.ty()));
            }
        }
    }
    #[test]fn direct_calls_reject_invalid_values_without_recursive_comparison(){
        use Value::*;use Op::*;
        for n in [f64::NAN,f64::INFINITY,f64::NEG_INFINITY]{
            assert!(unary(Neg,Float(n)).is_err());
            for op in [Eq,Ne,Lt,Le,Gt,Ge,Add,Sub,Mul,Div,Rem]{
                assert!(binary(op,Float(n),Float(1.0)).is_err());
                assert!(binary(op,Int(1),Float(n)).is_err());
            }
        }
        let huge=String("x".repeat(crate::MAX_STRING_BYTES+1).into());
        assert!(binary(Eq,huge.clone(),huge).is_err());
        let array=Array(crate::Array::new(Scalar::Int,vec![Int(1)]).unwrap());
        assert!(binary(Eq,array.clone(),array).is_err());
    }
}
