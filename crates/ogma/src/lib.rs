pub use ogma_diagnostics::{Diagnostic, Span};
pub use ogma_syntax::{lexer, parser};
pub use ogma_bytecode as bytecode;
pub use ogma_compiler as compiler;
pub use ogma_runtime as vm;
pub use ogma_optimizer as optimizer;
pub const MAX_SOURCE_BYTES: usize = 1024 * 1024;
pub fn compile(source: &str) -> Result<bytecode::Program, Diagnostic> {
    compile_with_limits(source,bytecode::VerifyLimits::default())
}
pub fn compile_with_limits(source:&str,limits:bytecode::VerifyLimits)->Result<bytecode::Program,Diagnostic>{
    if source.len() > MAX_SOURCE_BYTES { return Err(Diagnostic::new(Span { start: 0, end: 0 }, "source size limit exceeded")); }
    compiler::compile_with_limits(&parser::parse(lexer::lex(source)?)?,limits)
}
/// Named single-source compilation retains a portable source map.
pub fn compile_named(name:&str,source:&str)->Result<bytecode::Program,Diagnostic>{
    compile_named_with_limits(name,source,bytecode::VerifyLimits::default())
}
pub fn compile_named_with_limits(name:&str,source:&str,limits:bytecode::VerifyLimits)->Result<bytecode::Program,Diagnostic>{
    if source.len()>MAX_SOURCE_BYTES{return Err(Diagnostic::new(Span{start:0,end:0},"source size limit exceeded"));}
    let mut map=source_map::SourceMap::default();map.add(name,source)?;
    compile_with_limits(source,limits).map_err(|e|map.annotate(e))?.with_source_map(map)
}
pub fn run(source: &str, fuel: u64) -> Result<vm::Outcome, Diagnostic> {
    vm::execute(&compile(source)?, fuel)
}

pub fn compile_optimized(source:&str)->Result<bytecode::Program,Diagnostic>{
    optimizer::optimize_default(&compile(source)?,bytecode::VerifyLimits::default())
}
pub mod modules;
pub mod source_map;

#[cfg(test)]
mod budget_tests{
    use super::*;
    #[test]fn source_facade_preserves_explicit_codegen_limits_and_locations(){
        let limits=bytecode::VerifyLimits{instructions:2,..Default::default()};
        assert!(compile_with_limits("print(1);",limits).is_err());
        let e=compile_named_with_limits("main.ogm","print(1);",limits).unwrap_err();
        assert!(e.message.contains("main.ogm:1:"));
        assert!(e.message.contains("instruction count"));
        assert!(compile_named("main.ogm","print(1);").unwrap().source_map().is_some());
    }
}
