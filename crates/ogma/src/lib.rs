pub use ogma_diagnostics::{Diagnostic, Span};
pub use ogma_syntax::{lexer, parser};
pub use ogma_bytecode as bytecode;
pub use ogma_compiler as compiler;
pub use ogma_runtime as vm;
pub use ogma_optimizer as optimizer;
pub const MAX_SOURCE_BYTES: usize = 1024 * 1024;
pub fn compile(source: &str) -> Result<bytecode::Program, Diagnostic> {
    if source.len() > MAX_SOURCE_BYTES { return Err(Diagnostic::new(Span { start: 0, end: 0 }, "source size limit exceeded")); }
    compiler::compile(&parser::parse(lexer::lex(source)?)?)
}
/// Named single-source compilation retains a portable source map.
pub fn compile_named(name:&str,source:&str)->Result<bytecode::Program,Diagnostic>{
    if source.len()>MAX_SOURCE_BYTES{return Err(Diagnostic::new(Span{start:0,end:0},"source size limit exceeded"));}
    let mut map=source_map::SourceMap::default();map.add(name,source)?;
    compile(source).map_err(|e|map.annotate(e))?.with_source_map(map)
}
pub fn run(source: &str, fuel: u64) -> Result<vm::Outcome, Diagnostic> {
    vm::execute(&compile(source)?, fuel)
}

pub fn compile_optimized(source:&str)->Result<bytecode::Program,Diagnostic>{
    optimizer::optimize_default(&compile(source)?,bytecode::VerifyLimits::default())
}
pub mod modules;
pub mod source_map;
