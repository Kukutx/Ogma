//! Static operator signatures shared by the frontend and verifier.
use crate::{Op,Type};
pub fn numeric(t:Type)->bool{matches!(t,Type::Int|Type::Float)}
pub fn unary(op:Op,t:Type)->Option<Type>{
    match op{Op::Neg if numeric(t)=>Some(t),Op::Not if t==Type::Bool=>Some(t),_=>None}
}
pub fn binary(op:Op,a:Type,b:Type)->Option<Type>{
    if a.array_element().is_some()||b.array_element().is_some(){return None;}
    let numbers=numeric(a)&&numeric(b);
    match op{
        Op::Add if a==Type::String&&b==Type::String=>Some(Type::String),
        Op::Add|Op::Sub|Op::Mul|Op::Div|Op::Rem if numbers=>Some(if a==Type::Float||b==Type::Float{Type::Float}else{Type::Int}),
        Op::Eq|Op::Ne if numbers||a==b=>Some(Type::Bool),
        Op::Lt|Op::Le|Op::Gt|Op::Ge if numbers=>Some(Type::Bool),
        Op::And|Op::Or if a==Type::Bool&&b==Type::Bool=>Some(Type::Bool),
        _=>None,
    }
}
