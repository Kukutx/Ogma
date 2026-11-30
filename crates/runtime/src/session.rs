//! Resumable execution with one contiguous local-slot arena and a compact frame stack.
//! A session borrows a fixed program, host and sink; terminal errors cannot be resumed.
use crate::{host,Limits,OutputSink};
use ogma_bytecode::{eval,Instruction,Program,Value};
use ogma_diagnostics::{Diagnostic,Span};

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Progress{Paused,Halted}
#[derive(Debug,Clone,Copy,Default,PartialEq,Eq)]
pub struct Metrics{
    pub steps:u64,pub work:usize,pub calls:u64,pub tail_calls:u64,pub host_calls:usize,pub output_values:usize,
    pub string_alloc_bytes:usize,pub array_alloc_elements:usize,
    pub output_string_bytes:usize,pub output_array_elements:usize,
    pub peak_slots:usize,pub peak_stack:usize,pub peak_call_depth:usize,
}
#[derive(Debug,Clone,Copy)]
struct Frame{body:usize,pc:usize,slot_base:usize,stack_base:usize}
// Executing is a poison marker if an embedder catches an unwinding panic.
enum State{Active,Executing,Halted,Failed(Diagnostic)}
pub struct Session<'p,'h,S:?Sized,H:?Sized>{
    program:&'p Program,sink:&'h mut S,host:&'h mut H,limits:Limits,
    state:State,metrics:Metrics,tail_calls:bool,direct:bool,result:Option<Value>,
    frames:Vec<Frame>,slots:Vec<Option<Value>>,stack:Vec<Value>,
    body:usize,pc:usize,slot_base:usize,stack_base:usize,
}
fn error(message:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},message)}
// Reserve before changing execution state or invoking a host callback.
// The requested length is the logical requirement, not an allocator quota.
fn reserve_len<T>(buffer:&mut Vec<T>,len:usize)->Result<(),&'static str>{
    if len>buffer.len(){
        buffer.try_reserve(len-buffer.len()).map_err(|_|"runtime storage capacity exceeded")?;
    }
    Ok(())
}
fn local_slots(len:usize)->Result<Vec<Option<Value>>,Diagnostic>{
    let mut slots=Vec::new();
    reserve_len(&mut slots,len).map_err(error)?;
    slots.resize(len,None);
    Ok(slots)
}
impl<'p,'h,S:OutputSink+?Sized,H:host::Host+?Sized> Session<'p,'h,S,H>{
    pub fn new(program:&'p Program,limits:Limits,sink:&'h mut S,host:&'h mut H)->Result<Self,Diagnostic>{
        if program.slot_count()>limits.slots||program.slot_count()>limits.work{return Err(error("runtime memory limits exceeded"));}
        Ok(Self{program,sink,host,limits,state:State::Active,metrics:Metrics{peak_slots:program.slot_count(),work:program.slot_count(),..Metrics::default()},
            tail_calls:false,direct:false,result:None,frames:Vec::new(),slots:local_slots(program.slot_count())?,stack:Vec::new(),
            body:0,pc:0,slot_base:0,stack_base:0})
    }
    /// Invoke a verified function body directly, without running module entry.
    /// Body zero is not callable; IDs are local to this exact Program.
    /// Arguments are validated and charged before allocating execution storage.
    pub fn invoke(program:&'p Program,body:usize,args:&[Value],limits:Limits,sink:&'h mut S,host:&'h mut H)->Result<Self,Diagnostic>{
        let target=program.bodies().get(body).filter(|b|b.result.is_some()).ok_or_else(||error("invalid function body"))?;
        if args.len()!=target.params.len()||args.iter().zip(&target.params).any(|(v,t)|v.ty()!=*t){
            return Err(error("function argument type mismatch"));
        }
        if limits.call_depth==0{return Err(error("call depth limit exceeded"));}
        if limits.stack==0{return Err(error("operand stack limit exceeded"));}
        if target.slots>limits.slots{return Err(error("slot limit exceeded"));}
        let mut metrics=Metrics{peak_slots:target.slots,peak_call_depth:1,work:target.slots,..Metrics::default()};
        if metrics.work>limits.work{return Err(error("work budget exhausted"));}
        for arg in args{
            let (bytes,elements)=host::cost(arg).map_err(error)?;
            metrics.string_alloc_bytes=charge(metrics.string_alloc_bytes,bytes,limits.string_alloc_bytes).ok_or_else(||error("string allocation budget exhausted"))?;
            metrics.array_alloc_elements=charge(metrics.array_alloc_elements,elements,limits.array_alloc_elements).ok_or_else(||error("array allocation budget exhausted"))?;
            let work=bytes.checked_add(elements).ok_or_else(||error("work budget exhausted"))?;
            metrics.work=charge(metrics.work,work,limits.work).ok_or_else(||error("work budget exhausted"))?;
        }
        let mut slots=local_slots(target.slots)?;
        for (slot,arg) in slots.iter_mut().zip(args){*slot=Some(arg.clone());}
        Ok(Self{program,sink,host,limits,state:State::Active,metrics,
            tail_calls:false,direct:true,result:None,frames:Vec::new(),slots,stack:Vec::new(),
            body,pc:0,slot_base:0,stack_base:0})
    }
    /// Available only after a directly invoked function returns successfully.
    /// Unlike Print, the return value is not sent to the output sink.
    pub fn result(&self)->Option<&Value>{
        if matches!(self.state,State::Halted){self.result.as_ref()}else{None}
    }
    /// Opt in to proper tail calls for verified Call/Return pairs.
    /// Fuel counts executed instructions and call depth counts physical frames.
    /// Default sessions retain the previous resource-limit semantics.
    pub fn with_tail_calls(mut self)->Self{self.tail_calls=true;self}
    pub fn metrics(&self)->Metrics{self.metrics}
    /// Cancel a paused or not-yet-started session. Cancellation is terminal,
    /// retains metrics and already delivered effects, and releases VM memory.
    /// Returns false for a halted, failed or unwind-poisoned session.
    pub fn cancel(&mut self)->bool{
        if !matches!(self.state,State::Active){return false;}
        let span=self.program.bodies()[self.body].code.get(self.pc)
            .map_or(Span{start:0,end:0},|loc|loc.span);
        self.state=State::Failed(Diagnostic::new(span,"execution cancelled"));
        self.release_execution_memory();true
    }
    /// Execute at most slice instructions, never replenishing global fuel.
    /// A zero-length slice does not execute user code. On an error, all
    /// subsequent calls return the same diagnostic without repeating effects.
    pub fn run_slice(&mut self,slice:u64)->Result<Progress,Diagnostic>{
        match &self.state{
            State::Halted=>return Ok(Progress::Halted),
            State::Failed(e)=>return Err(e.clone()),
            State::Executing=>{
                // A previous slice unwound through a trusted host/sink or
                // another panic. The PC and operands may be inconsistent.
                let e=error("execution interrupted by unwind");
                self.state=State::Failed(e.clone());self.release_execution_memory();
                return Err(e);
            }
            State::Active=>{}
        }
        if slice==0{return Ok(Progress::Paused);}
        // Mark once per slice, not once per instruction. If a callback panics
        // and the caller catches it, a subsequent call cannot resume the VM.
        self.state=State::Executing;
        for _ in 0..slice{
            match self.step(){
                Ok(true)=>{self.state=State::Halted;self.release_execution_memory();return Ok(Progress::Halted);}
                Ok(false)=>{},
                Err(e)=>{self.state=State::Failed(e.clone());self.release_execution_memory();return Err(e);}
            }
        }
        self.state=State::Active;
        Ok(Progress::Paused)
    }
    fn release_execution_memory(&mut self){self.stack=Vec::new();self.slots=Vec::new();self.frames=Vec::new();}
    fn step(&mut self)->Result<bool,Diagnostic>{
        let loc=self.program.bodies()[self.body].code.get(self.pc).ok_or_else(||error("instruction pointer out of range"))?;
        let err=|s:&str|Diagnostic::new(loc.span,s);
        if self.metrics.steps>=self.limits.fuel{return Err(err("instruction budget exhausted"));}
        self.metrics.work=charge(self.metrics.work,1,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
        self.metrics.steps+=1;self.pc+=1;
        use Instruction::*;
        // Static per-body maxima are verification facts, not actual global
        // stack usage. Meter each growth before mutating the operand stack.
        if matches!(&loc.instruction,Push(_)|Load(_)|MakeArray(_,0)|MakeNestedArray(_,0)){
            let next=charge(self.stack.len(),1,self.limits.stack).ok_or_else(||err("operand stack limit exceeded"))?;
            reserve_len(&mut self.stack,next).map_err(err)?;
        }
        match &loc.instruction{
            Push(v)=>self.stack.push(v.clone()),
            Load(i)=>{
                let value=self.slots.get(self.slot_base+*i).cloned().flatten().ok_or_else(||err("uninitialized slot"))?;
                self.stack.push(value);
            }
            Store(i)=>{
                let value=self.stack.pop().ok_or_else(||err("stack underflow"))?;
                *self.slots.get_mut(self.slot_base+*i).ok_or_else(||err("invalid slot"))?=Some(value);
            }
            Promote=>{let v=self.stack.pop().ok_or_else(||err("stack underflow"))?;self.stack.push(eval::promote(v).map_err(err)?);}
            Unary(op)=>{let v=self.stack.pop().ok_or_else(||err("stack underflow"))?;self.stack.push(eval::unary(*op,v).map_err(err)?);}
            Binary(op)=>{
                let b=self.stack.pop().ok_or_else(||err("stack underflow"))?;
                let a=self.stack.pop().ok_or_else(||err("stack underflow"))?;
                if matches!((&a,&b),(Value::String(_),Value::String(_))){
                    let bytes=a.string_bytes().checked_add(b.string_bytes()).ok_or_else(||err("string size overflow"))?;
                    self.metrics.work=charge(self.metrics.work,bytes,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                }
                if *op==ogma_bytecode::Op::Add&&matches!((&a,&b),(Value::String(_),Value::String(_))){
                    let n=a.string_bytes().checked_add(b.string_bytes()).ok_or_else(||err("string size overflow"))?;
                    self.metrics.string_alloc_bytes=charge(self.metrics.string_alloc_bytes,n,self.limits.string_alloc_bytes).ok_or_else(||err("string allocation budget exhausted"))?;
                }
                self.stack.push(eval::binary(*op,a,b).map_err(err)?);
            }
            MakeArray(_,n)|MakeNestedArray(_,n)=>{
                let element=match &loc.instruction{
                    MakeArray(s,_)=>s.ty(),MakeNestedArray(t,_)=>*t,_=>unreachable!(),
                };
                let start=self.stack.len().checked_sub(*n).filter(|i|*i>=self.stack_base).ok_or_else(||err("array stack underflow"))?;
                self.metrics.array_alloc_elements=charge(self.metrics.array_alloc_elements,*n,self.limits.array_alloc_elements).ok_or_else(||err("array allocation budget exhausted"))?;
                self.metrics.work=charge(self.metrics.work,*n,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                let mut values=Vec::new();
                values.try_reserve_exact(*n).map_err(|_|err("array storage capacity exceeded"))?;
                values.extend(self.stack.drain(start..));
                let array=ogma_bytecode::Array::from_values(element,values).map_err(err)?;
                self.stack.push(Value::Array(array));
            }
            Index=>{
                let Some(Value::Int(i))=self.stack.pop()else{return Err(err("array index must be int"));};
                let Some(Value::Array(a))=self.stack.pop()else{return Err(err("index requires array"));};
                let i=usize::try_from(i).map_err(|_|err("array index out of bounds"))?;
                self.stack.push(a.values().get(i).cloned().ok_or_else(||err("array index out of bounds"))?);
            }
            Length=>{
                let Some(Value::Array(a))=self.stack.pop()else{return Err(err("len requires array"));};
                self.stack.push(Value::Int(a.values().len() as i64));
            }
            Jump(target)=>self.pc=*target,
            JumpFalse(target)=>match self.stack.pop(){Some(Value::Bool(false))=>self.pc=*target,Some(Value::Bool(true))=>{},_=>return Err(err("invalid condition"))},
            Pop=>{self.stack.pop().ok_or_else(||err("stack underflow"))?;}
            Print=>{
                if self.metrics.output_values>=self.limits.output_values{return Err(err("output limit exceeded"));}
                let value=self.stack.pop().ok_or_else(||err("stack underflow"))?;
                let elements=if let Value::Array(a)=&value{a.logical_elements()}else{0};
                let next_elements=charge(self.metrics.output_array_elements,elements,self.limits.output_array_elements).ok_or_else(||err("output array element limit exceeded"))?;
                let bytes=value.string_bytes();
                let next_bytes=charge(self.metrics.output_string_bytes,bytes,self.limits.output_bytes).ok_or_else(||err("output byte limit exceeded"))?;
                let cost=elements.checked_add(bytes).ok_or_else(||err("output work overflow"))?;
                self.metrics.work=charge(self.metrics.work,cost,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                self.sink.emit(value).map_err(|message|Diagnostic::new(loc.span,format!("host output: {message}")))?;
                self.metrics.output_values+=1;self.metrics.output_array_elements=next_elements;self.metrics.output_string_bytes=next_bytes;
            }
            HostCall(sig)=>{
                if self.metrics.host_calls>=self.limits.host_calls{return Err(err("host call limit exceeded"));}
                let start=self.stack.len().checked_sub(sig.params.len()).filter(|i|*i>=self.stack_base).ok_or_else(||err("host argument stack underflow"))?;
                if self.stack[start..].iter().zip(&sig.params).any(|(v,t)|v.ty()!=*t){return Err(err("host argument type mismatch"));}
                // Reject a call whose result cannot fit before invoking the host.
                if start>=self.limits.stack{return Err(err("operand stack limit exceeded"));}
                // The logical size of arguments crosses the host boundary on
                // every call, even when immutable backing is shared. Charge
                // before invoking a callback that may have external effects.
                let mut cost=sig.params.len();
                for arg in &self.stack[start..]{
                    let (bytes,elements)=host::cost(arg).map_err(err)?;
                    cost=cost.checked_add(bytes).and_then(|n|n.checked_add(elements)).ok_or_else(||err("host work overflow"))?;
                }
                self.metrics.work=charge(self.metrics.work,cost,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                // A zero-argument call can grow the operand arena.
                reserve_len(&mut self.stack,start+1).map_err(err)?;
                self.metrics.host_calls+=1;
                let value=self.host.call(sig,&self.stack[start..]).map_err(|message|Diagnostic::new(loc.span,format!("host call: {message}")))?;
                if value.ty()!=sig.result{return Err(err("host return type mismatch"));}
                let (bytes,elements)=host::cost(&value).map_err(err)?;
                let cost=bytes.checked_add(elements).ok_or_else(||err("host work overflow"))?;
                self.metrics.work=charge(self.metrics.work,cost,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                self.metrics.string_alloc_bytes=charge(self.metrics.string_alloc_bytes,bytes,self.limits.string_alloc_bytes).ok_or_else(||err("string allocation budget exhausted"))?;
                self.metrics.array_alloc_elements=charge(self.metrics.array_alloc_elements,elements,self.limits.array_alloc_elements).ok_or_else(||err("array allocation budget exhausted"))?;
                self.stack.truncate(start);self.stack.push(value);
            }
            Call(target)=>{
                let callee=&self.program.bodies()[*target];
                let arg_base=self.stack.len().checked_sub(callee.params.len()).filter(|i|*i>=self.stack_base).ok_or_else(||err("argument stack underflow"))?;
                if self.stack[arg_base..].iter().zip(&callee.params).any(|(v,t)|v.ty()!=*t){return Err(err("argument type mismatch"));}
                // A function always returns one value; do not start executing
                // a frame that cannot publish that result to its caller.
                if arg_base>=self.limits.stack{return Err(err("operand stack limit exceeded"));}
                // The verified return immediately following this call consumes
                // exactly its result. No other operand may remain in this frame.
                let tail=self.tail_calls&&(self.direct||!self.frames.is_empty())&&arg_base==self.stack_base&&
                    callee.result==self.program.bodies()[self.body].result&&
                    self.program.bodies()[self.body].code.get(self.pc).is_some_and(|l|matches!(l.instruction,Return));
                if !tail&&self.frames.len()+usize::from(self.direct)>=self.limits.call_depth{return Err(err("call depth limit exceeded"));}
                let next_base=if tail{self.slot_base}else{self.slots.len()};
                let next_total=charge(next_base,callee.slots,self.limits.slots).ok_or_else(||err("slot limit exceeded"))?;
                let clear=if tail{self.slots.len()-self.slot_base}else{0};
                let cost=callee.slots.checked_add(clear).ok_or_else(||err("work budget exhausted"))?;
                self.metrics.work=charge(self.metrics.work,cost,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                reserve_len(&mut self.slots,next_total).map_err(err)?;
                if !tail{
                    let next_frames=self.frames.len().checked_add(1).ok_or_else(||err("call depth limit exceeded"))?;
                    reserve_len(&mut self.frames,next_frames).map_err(err)?;
                }
                if tail{self.slots.truncate(next_base);self.metrics.tail_calls+=1;}
                self.slots.resize(next_total,None);
                for (i,value) in self.stack.drain(arg_base..).enumerate(){self.slots[next_base+i]=Some(value);}
                if !tail{self.frames.push(Frame{body:self.body,pc:self.pc,slot_base:self.slot_base,stack_base:self.stack_base});}
                self.body=*target;self.pc=0;self.slot_base=next_base;self.stack_base=arg_base;
                self.metrics.calls+=1;
                self.metrics.peak_slots=self.metrics.peak_slots.max(next_total);
                self.metrics.peak_call_depth=self.metrics.peak_call_depth.max(self.frames.len()+usize::from(self.direct));
            }
            Return=>{
                let value=self.stack.pop().ok_or_else(||err("missing return value"))?;
                if self.stack.len()!=self.stack_base||Some(value.ty())!=self.program.bodies()[self.body].result{return Err(err("invalid return value"));}
                // Retiring a frame visits its local slots, just as a tail
                // call does. Charge that normal-path work before restoring
                // the caller or publishing a directly invoked result.
                let cleared=self.slots.len()-self.slot_base;
                self.metrics.work=charge(self.metrics.work,cleared,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                if self.frames.is_empty()&&self.direct{
                    // The return crosses the same resource boundary as Print.
                    // Do not publish it to the sink or retain it on failure.
                    if self.metrics.output_values>=self.limits.output_values{return Err(err("output limit exceeded"));}
                    let (bytes,elements)=host::cost(&value).map_err(err)?;
                    let next_bytes=charge(self.metrics.output_string_bytes,bytes,self.limits.output_bytes).ok_or_else(||err("output byte limit exceeded"))?;
                    let next_elements=charge(self.metrics.output_array_elements,elements,self.limits.output_array_elements).ok_or_else(||err("output array element limit exceeded"))?;
                    let cost=bytes.checked_add(elements).ok_or_else(||err("output work overflow"))?;
                    self.metrics.work=charge(self.metrics.work,cost,self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                    self.metrics.output_values+=1;self.metrics.output_string_bytes=next_bytes;self.metrics.output_array_elements=next_elements;
                    self.result=Some(value);return Ok(true);
                }
                let caller=self.frames.pop().ok_or_else(||err("return without caller"))?;
                self.slots.truncate(self.slot_base);
                self.body=caller.body;self.pc=caller.pc;self.slot_base=caller.slot_base;self.stack_base=caller.stack_base;
                self.stack.push(value);
            }
            Trap=>return Err(err("missing return")),
            Halt=>{
                self.metrics.work=charge(self.metrics.work,self.slots.len(),self.limits.work).ok_or_else(||err("work budget exhausted"))?;
                return Ok(true);
            },
        }
        if self.stack.len()>self.limits.stack{return Err(err("operand stack limit exceeded"));}
        self.metrics.peak_stack=self.metrics.peak_stack.max(self.stack.len());
        Ok(false)
    }
}
fn charge(used:usize,additional:usize,limit:usize)->Option<usize>{used.checked_add(additional).filter(|n|*n<=limit)}

#[cfg(test)]
mod frame_work_tests{
    use super::*;
    use ogma_bytecode::{Body,Located,Type,VerifyLimits};
    fn code(ops:Vec<Instruction>)->Vec<Located>{
        ops.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect()
    }
    fn program()->Program{
        use Instruction::*;
        Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:code(vec![Call(1),Print,Halt])},
            Body{name:"f".into(),params:vec![],result:Some(Type::Int),slots:100,code:code(vec![Push(Value::Int(7)),Return])},
        ],VerifyLimits::default()).unwrap()
    }
    #[test]fn execution_arena_reservation_errors_preserve_existing_elements(){
        let mut values=vec![Value::Int(7)];
        assert!(reserve_len(&mut values,usize::MAX).is_err());
        assert_eq!(values,vec![Value::Int(7)]);
        reserve_len(&mut values,16).unwrap();
        assert_eq!(values,vec![Value::Int(7)]);assert!(values.capacity()>=16);
        assert!(local_slots(usize::MAX).is_err());
        assert_eq!(local_slots(3).unwrap(),vec![None,None,None]);
    }
    #[test]fn ordinary_return_charges_frame_retirement_before_caller_effects(){
        let p=program();let mut out=Vec::new();let mut host=host::Deny;
        {
            let mut s=Session::new(&p,Limits{work:103,..Limits::default()},&mut out,&mut host).unwrap();
            assert_eq!(s.run_slice(2),Ok(Progress::Paused));
            assert_eq!(s.metrics().work,102);
            let e=s.run_slice(1).unwrap_err();
            assert!(e.message.contains("work budget"));
            assert_eq!(s.metrics().work,103);
            assert_eq!(s.run_slice(10).unwrap_err(),e);
            assert!(s.slots.is_empty()&&s.frames.is_empty());
        }
        assert!(out.is_empty());
        {
            let mut s=Session::new(&p,Limits{work:205,..Limits::default()},&mut out,&mut host).unwrap();
            assert_eq!(s.run_slice(100),Ok(Progress::Halted));
            assert_eq!(s.metrics().work,205);
        }
        assert_eq!(out,vec![Value::Int(7)]);
    }
    #[test]fn direct_return_and_entry_halt_charge_slot_retirement(){
        let p=program();let mut out=Vec::new();let mut host=host::Deny;
        for work in [201,202]{
            let mut s=Session::invoke(&p,1,&[],Limits{work,..Limits::default()},&mut out,&mut host).unwrap();
            if work==201{
                assert!(s.run_slice(100).unwrap_err().message.contains("work budget"));
                assert_eq!(s.result(),None);
            }else{
                assert_eq!(s.run_slice(100),Ok(Progress::Halted));
                assert_eq!(s.result(),Some(&Value::Int(7)));
                assert_eq!(s.metrics().work,202);
            }
        }
        assert!(out.is_empty());
        let p=Program::new(code(vec![Instruction::Halt]),100,VerifyLimits::default()).unwrap();
        for work in [200,201]{
            let mut s=Session::new(&p,Limits{work,..Limits::default()},&mut out,&mut host).unwrap();
            if work==200{assert!(s.run_slice(1).unwrap_err().message.contains("work budget"));}
            else{assert_eq!(s.run_slice(1),Ok(Progress::Halted));assert_eq!(s.metrics().work,201);}
        }
    }
}
