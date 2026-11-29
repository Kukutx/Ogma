pub use veyra_diagnostics::{Diagnostic, Span};
pub use veyra_syntax::{lexer, parser};
pub use veyra_bytecode as bytecode;
pub use veyra_compiler as compiler;
pub use veyra_runtime as vm;
pub use veyra_optimizer as optimizer;
pub const MAX_SOURCE_BYTES: usize = 1024 * 1024;
pub fn compile(source: &str) -> Result<bytecode::Program, Diagnostic> {
    if source.len() > MAX_SOURCE_BYTES { return Err(Diagnostic::new(Span { start: 0, end: 0 }, "source size limit exceeded")); }
    compiler::compile(&parser::parse(lexer::lex(source)?)?)
}
pub fn run(source: &str, fuel: u64) -> Result<vm::Outcome, Diagnostic> {
    vm::execute(&compile(source)?, fuel)
}

pub fn compile_optimized(source:&str)->Result<bytecode::Program,Diagnostic>{
    optimizer::optimize_default(&compile(source)?,bytecode::VerifyLimits::default())
}
pub mod modules;
