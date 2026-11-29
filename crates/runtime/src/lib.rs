use pyc_diagnostics::{Diagnostic, Span};
use pyc_bytecode::{Instruction, Program, Op, Value};

#[derive(Debug, PartialEq)]
pub struct Outcome { pub output: Vec<Value>, pub steps: u64 }
#[derive(Debug, Clone, Copy)]
pub struct Limits { pub fuel: u64, pub output_values: usize, pub slots: usize, pub stack: usize }
impl Default for Limits { fn default() -> Self { Self { fuel: 1_000_000, output_values: 65_536, slots: 65_536, stack: 4096 } } }
pub fn execute(program: &Program, fuel: u64) -> Result<Outcome, Diagnostic> {
    execute_with_limits(program, Limits { fuel, ..Limits::default() })
}
pub fn execute_with_limits(program: &Program, limits: Limits) -> Result<Outcome, Diagnostic> {
    if program.slot_count() > limits.slots || program.max_stack() > limits.stack { return Err(Diagnostic::new(Span { start: 0, end: 0 }, "runtime memory limits exceeded")); }
    let mut pc = 0usize;
    let mut slots = vec![None; program.slot_count()];
    let mut stack = Vec::with_capacity(program.max_stack());
    let mut output = Vec::new();
    let mut steps = 0;
    loop {
        let loc = program.instructions().get(pc).ok_or_else(|| Diagnostic::new(Span { start: 0, end: 0 }, "instruction pointer out of range"))?;
        let err = |s: &str| Diagnostic::new(loc.span, s);
        if steps >= limits.fuel { return Err(err("instruction budget exhausted")); }
        steps += 1; pc += 1;
        use Instruction::*;
        match loc.instruction {
            Push(v) => stack.push(v),
            Load(i) => stack.push(slots.get(i).copied().flatten().ok_or_else(|| err("uninitialized slot"))?),
            Store(i) => { let v = stack.pop().ok_or_else(|| err("stack underflow"))?; *slots.get_mut(i).ok_or_else(|| err("invalid slot"))? = Some(v); }
            Promote => { let Some(Value::Int(v)) = stack.pop() else { return Err(err("invalid promotion")); }; stack.push(Value::Float(v as f64)); }
            Unary(op) => {
                let v = stack.pop().ok_or_else(|| err("stack underflow"))?;
                let r = match (op, v) {
                    (Op::Neg, Value::Int(v)) => Value::Int(v.checked_neg().ok_or_else(|| err("integer overflow"))?),
                    (Op::Neg, Value::Float(v)) => Value::Float(-v),
                    (Op::Not, Value::Bool(v)) => Value::Bool(!v),
                    _ => return Err(err("invalid unary operand")),
                };
                stack.push(r);
            }
            Binary(op) => {
                let b = stack.pop().ok_or_else(|| err("stack underflow"))?;
                let a = stack.pop().ok_or_else(|| err("stack underflow"))?;
                stack.push(binary(op, a, b).map_err(err)?);
            }
            Jump(target) => pc = target,
            JumpFalse(target) => match stack.pop() { Some(Value::Bool(false)) => pc = target, Some(Value::Bool(true)) => {}, _ => return Err(err("invalid condition")) },
            Pop => { stack.pop().ok_or_else(|| err("stack underflow"))?; }
            Print => {
                if output.len() >= limits.output_values { return Err(err("output limit exceeded")); }
                output.push(stack.pop().ok_or_else(|| err("stack underflow"))?);
            }
            Halt => return Ok(Outcome { output, steps }),
        }
    }
}
fn binary(op: Op, a: Value, b: Value) -> Result<Value, &'static str> {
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
