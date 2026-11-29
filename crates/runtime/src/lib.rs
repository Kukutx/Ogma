pub mod host;
use pyc_diagnostics::{Diagnostic, Span};
use pyc_bytecode::{Instruction, Program, Value, eval};

#[derive(Debug, PartialEq)]
pub struct Outcome { pub output: Vec<Value>, pub steps: u64 }
#[derive(Debug, Clone, Copy)]
pub struct Limits { pub fuel: u64, pub output_values: usize, pub slots: usize, pub stack: usize, pub call_depth: usize, pub string_alloc_bytes: usize, pub output_bytes: usize, pub array_alloc_elements:usize, pub output_array_elements:usize, pub host_calls:usize }
impl Default for Limits { fn default() -> Self { Self { fuel: 1_000_000, output_values: 65_536, slots: 65_536, stack: 4096, call_depth: 128, string_alloc_bytes: 8*1024*1024, output_bytes: 8*1024*1024, array_alloc_elements:262_144, output_array_elements:262_144, host_calls:1024 } } }
pub fn execute(program: &Program, fuel: u64) -> Result<Outcome, Diagnostic> {
    execute_with_limits(program, Limits { fuel, ..Limits::default() })
}
pub fn execute_with_limits(program: &Program, limits: Limits) -> Result<Outcome, Diagnostic> {
    let mut output=Vec::new();
    let steps=execute_to(program,limits,&mut output)?;
    Ok(Outcome{output,steps})
}
/// Host-controlled output capability. No ambient filesystem or network access.
pub trait OutputSink {
    fn emit(&mut self, value:Value)->Result<(),String>;
}
impl OutputSink for Vec<Value>{
    fn emit(&mut self,value:Value)->Result<(),String>{self.push(value);Ok(())}
}
/// Runs with the same limits as the collecting API, but delegates output to the host.
/// A sink may have side effects even if execution later fails.
pub fn execute_to<S:OutputSink+?Sized>(program:&Program,limits:Limits,sink:&mut S)->Result<u64,Diagnostic>{
    execute_with_host(program,limits,sink,&mut host::Deny)
}
/// Host callbacks are trusted code. They may perform side effects, block, or
/// allocate outside VM budgets; the embedder must enforce external isolation.
pub fn execute_with_host<S:OutputSink+?Sized,H:host::Host+?Sized>(program:&Program,limits:Limits,sink:&mut S,host:&mut H)->Result<u64,Diagnostic>{
    if program.slot_count() > limits.slots || program.max_stack() > limits.stack { return Err(Diagnostic::new(Span { start: 0, end: 0 }, "runtime memory limits exceeded")); }
    struct Frame { body: usize, pc: usize, slots: Vec<Option<Value>>, base: usize }
    let mut frames: Vec<Frame> = Vec::new();
    let mut body = 0usize;
    let mut base = 0usize;
    let mut total_slots = program.slot_count();
    let mut pc = 0usize;
    let mut slots = vec![None; program.slot_count()];
    let mut stack = Vec::with_capacity(program.max_stack());
    let mut output_count=0usize;
    let mut array_alloc=0usize;
    let mut output_elements=0usize;
    let mut string_alloc=0usize;
    let mut output_bytes=0usize;
    let mut steps = 0;
    let mut host_calls=0usize;
    loop {
        let loc = program.bodies()[body].code.get(pc).ok_or_else(|| Diagnostic::new(Span { start: 0, end: 0 }, "instruction pointer out of range"))?;
        let err = |s: &str| Diagnostic::new(loc.span, s);
        if steps >= limits.fuel { return Err(err("instruction budget exhausted")); }
        steps += 1; pc += 1;
        use Instruction::*;
        match loc.instruction.clone() {
            Push(v) => stack.push(v),
            Load(i) => stack.push(slots.get(i).cloned().flatten().ok_or_else(|| err("uninitialized slot"))?),
            Store(i) => { let v = stack.pop().ok_or_else(|| err("stack underflow"))?; *slots.get_mut(i).ok_or_else(|| err("invalid slot"))? = Some(v); }
            Promote => { let v=stack.pop().ok_or_else(||err("stack underflow"))?;stack.push(eval::promote(v).map_err(err)?); }
            Unary(op) => {
                let v = stack.pop().ok_or_else(|| err("stack underflow"))?;
                stack.push(eval::unary(op,v).map_err(err)?);
            }
            Binary(op) => {
                let b = stack.pop().ok_or_else(|| err("stack underflow"))?;
                let a = stack.pop().ok_or_else(|| err("stack underflow"))?;
                if op==pyc_bytecode::Op::Add && matches!((&a,&b),(Value::String(_),Value::String(_))){
                    let n=a.string_bytes().checked_add(b.string_bytes()).ok_or_else(||err("string size overflow"))?;
                    string_alloc=string_alloc.checked_add(n).filter(|n|*n<=limits.string_alloc_bytes).ok_or_else(||err("string allocation budget exhausted"))?;
                }
                stack.push(eval::binary(op, a, b).map_err(err)?);
            }
            MakeArray(element,n)=>{
                let start=stack.len().checked_sub(n).filter(|i|*i>=base).ok_or_else(||err("array stack underflow"))?;
                array_alloc=array_alloc.checked_add(n).filter(|n|*n<=limits.array_alloc_elements).ok_or_else(||err("array allocation budget exhausted"))?;
                let array=pyc_bytecode::Array::new(element,stack.split_off(start)).map_err(err)?;
                stack.push(Value::Array(array));
            }
            Index=>{
                let Some(Value::Int(index))=stack.pop()else{return Err(err("array index must be int"));};
                let Some(Value::Array(array))=stack.pop()else{return Err(err("index requires array"));};
                let index=usize::try_from(index).map_err(|_|err("array index out of bounds"))?;
                stack.push(array.values().get(index).cloned().ok_or_else(||err("array index out of bounds"))?);
            }
            Length=>{
                let Some(Value::Array(array))=stack.pop()else{return Err(err("len requires array"));};
                stack.push(Value::Int(array.values().len() as i64));
            }
            Jump(target) => pc = target,
            JumpFalse(target) => match stack.pop() { Some(Value::Bool(false)) => pc = target, Some(Value::Bool(true)) => {}, _ => return Err(err("invalid condition")) },
            Pop => { stack.pop().ok_or_else(|| err("stack underflow"))?; }
            Print => {
                if output_count >= limits.output_values { return Err(err("output limit exceeded")); }
                let value=stack.pop().ok_or_else(||err("stack underflow"))?;
                if let Value::Array(a)=&value{
                    output_elements=output_elements.checked_add(a.values().len()).filter(|n|*n<=limits.output_array_elements).ok_or_else(||err("output array element limit exceeded"))?;
                }
                output_bytes=output_bytes.checked_add(value.string_bytes()).filter(|n|*n<=limits.output_bytes).ok_or_else(||err("output byte limit exceeded"))?;
                sink.emit(value).map_err(|message|Diagnostic::new(loc.span,format!("host output: {message}")))?;
                output_count+=1;
            }
            HostCall(sig)=>{
                if host_calls>=limits.host_calls{return Err(err("host call limit exceeded"));}
                let start=stack.len().checked_sub(sig.params.len()).filter(|i|*i>=base).ok_or_else(||err("host argument stack underflow"))?;
                if stack[start..].iter().zip(&sig.params).any(|(v,t)|v.ty()!=*t){return Err(err("host argument type mismatch"));}
                host_calls+=1;
                let value=host.call(&sig,&stack[start..]).map_err(|message|Diagnostic::new(loc.span,format!("host call: {message}")))?;
                if value.ty()!=sig.result{return Err(err("host return type mismatch"));}
                let (bytes,elements)=host::cost(&value).map_err(err)?;
                string_alloc=string_alloc.checked_add(bytes).filter(|n|*n<=limits.string_alloc_bytes).ok_or_else(||err("string allocation budget exhausted"))?;
                array_alloc=array_alloc.checked_add(elements).filter(|n|*n<=limits.array_alloc_elements).ok_or_else(||err("array allocation budget exhausted"))?;
                stack.truncate(start);stack.push(value);
            }
            Call(target) => {
                let callee=&program.bodies()[target];
                if frames.len() >= limits.call_depth { return Err(err("call depth limit exceeded")); }
                let new_total=total_slots.checked_add(callee.slots).ok_or_else(||err("slot limit exceeded"))?;
                if new_total>limits.slots {return Err(err("slot limit exceeded"));}
                let argc=callee.params.len();
                let arg_base=stack.len().checked_sub(argc).filter(|i|*i>=base).ok_or_else(||err("argument stack underflow"))?;
                if stack[arg_base..].iter().zip(&callee.params).any(|(v,t)|v.ty()!=*t) {return Err(err("argument type mismatch"));}
                let mut next=vec![None;callee.slots];
                for (i,value) in stack.drain(arg_base..).enumerate() {next[i]=Some(value);}
                frames.push(Frame{body,pc,slots,base});
                slots=next; total_slots=new_total; body=target; base=arg_base; pc=0;
            }
            Return => {
                let value=stack.pop().ok_or_else(||err("missing return value"))?;
                if stack.len()!=base || Some(value.ty())!=program.bodies()[body].result {return Err(err("invalid return value"));}
                total_slots-=slots.len();
                let caller=frames.pop().ok_or_else(||err("return without caller"))?;
                body=caller.body; pc=caller.pc; slots=caller.slots; base=caller.base; stack.push(value);
            }
            Trap => return Err(err("missing return")),
            Halt => return Ok(steps),
        }
        if stack.len()>limits.stack {return Err(err("operand stack limit exceeded"));}
    }
}
