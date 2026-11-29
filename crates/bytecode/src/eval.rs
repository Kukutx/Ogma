//! Shared checked scalar semantics. Used by execution and optimization.
use crate::{Op, Value};
pub fn promote(v:Value)->Result<Value,&'static str>{
    match v{Value::Int(n)=>Ok(Value::Float(n as f64)),_=>Err("invalid promotion")}
}
pub fn unary(op:Op,v:Value)->Result<Value,&'static str>{
    Ok(match (op,v){
        (Op::Neg,Value::Int(n))=>Value::Int(n.checked_neg().ok_or("integer overflow")?),
        (Op::Neg,Value::Float(n))=>Value::Float(-n),
        (Op::Not,Value::Bool(b))=>Value::Bool(!b),
        _=>return Err("invalid unary operand"),
    })
}
pub fn binary(op: Op, a: Value, b: Value) -> Result<Value, &'static str> {
    use Value::*;
    use Op::*;
    if let (Int(x), Int(y)) = (a, b) {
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
    let num = |v| match v { Int(x) => Some(x as f64), Float(x) => Some(x), _ => None };
    if let (Some(x), Some(y)) = (num(a), num(b)) {
        let value = match op {
            Eq => return Ok(Bool(x == y)), Ne => return Ok(Bool(x != y)),
            Lt => return Ok(Bool(x < y)), Le => return Ok(Bool(x <= y)), Gt => return Ok(Bool(x > y)), Ge => return Ok(Bool(x >= y)),
            Div | Rem if y == 0.0 => return Err("division by zero"),
            Add => x + y, Sub => x - y, Mul => x * y, Div => x / y, Rem => x % y,
            _ => return Err("invalid numeric operation"),
        };
        return if value.is_finite() { Ok(Float(value)) } else { Err("non-finite arithmetic result") };
    }
    match op {
        Eq if a.ty() == b.ty() => Ok(Bool(a == b)), Ne if a.ty() == b.ty() => Ok(Bool(a != b)),
        _ => Err("invalid binary operands"),
    }
}
