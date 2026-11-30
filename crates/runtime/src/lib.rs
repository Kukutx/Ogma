pub mod host;
use ogma_diagnostics::{Diagnostic, Span};
use ogma_bytecode::{Program, Value};

#[derive(Debug, PartialEq)]
pub struct Outcome { pub output: Vec<Value>, pub steps: u64 }
#[derive(Debug, Clone, Copy)]
pub struct Limits { pub fuel: u64, pub output_values: usize, pub slots: usize, pub stack: usize, pub call_depth: usize, pub string_alloc_bytes: usize, pub output_bytes: usize, pub array_alloc_elements:usize, pub output_array_elements:usize, pub host_calls:usize, pub work:usize }
impl Default for Limits { fn default() -> Self { Self { fuel: 1_000_000, output_values: 65_536, slots: 65_536, stack: 4096, call_depth: 128, string_alloc_bytes: 8*1024*1024, output_bytes: 8*1024*1024, array_alloc_elements:262_144, output_array_elements:262_144, host_calls:1024, work:64*1024*1024 } } }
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
    fn emit(&mut self,value:Value)->Result<(),String>{
        self.try_reserve(1).map_err(|_|"output storage capacity exceeded".to_owned())?;
        self.push(value);Ok(())
    }
}
/// Runs with the same limits as the collecting API, but delegates output to the host.
/// A sink may have side effects even if execution later fails.
pub fn execute_to<S:OutputSink+?Sized>(program:&Program,limits:Limits,sink:&mut S)->Result<u64,Diagnostic>{
    execute_with_host(program,limits,sink,&mut host::Deny)
}
pub mod session;
pub use session::{Session,Progress,Metrics};
/// Host callbacks are trusted code. They may perform side effects, block, or
/// allocate outside VM budgets; the embedder must enforce external isolation.
pub fn execute_with_host<S:OutputSink+?Sized,H:host::Host+?Sized>(program:&Program,limits:Limits,sink:&mut S,host:&mut H)->Result<u64,Diagnostic>{
    let mut session=Session::new(program,limits,sink,host)?;
    match session.run_slice(u64::MAX)?{
        Progress::Halted=>Ok(session.metrics().steps),
        Progress::Paused=>Err(Diagnostic::new(Span{start:0,end:0},"instruction budget exhausted")),
    }
}

/// Direct invocation with a separate typed result and the caller's capabilities.
/// Use Session::invoke for slicing, cancellation, metrics or tail-call options.
pub fn invoke_with_host<S:OutputSink+?Sized,H:host::Host+?Sized>(program:&Program,body:usize,args:&[Value],limits:Limits,sink:&mut S,host:&mut H)->Result<Value,Diagnostic>{
    let mut session=Session::invoke(program,body,args,limits,sink,host)?;
    match session.run_slice(u64::MAX)?{
        Progress::Halted=>session.result().cloned().ok_or_else(||Diagnostic::new(Span{start:0,end:0},"missing function result")),
        Progress::Paused=>Err(Diagnostic::new(Span{start:0,end:0},"instruction budget exhausted")),
    }
}
