#![forbid(unsafe_code)]
pub mod lexer;
pub mod parser;
pub mod compiler;
pub mod vm;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span { pub start: usize, pub end: usize }
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic { pub span: Span, pub message: String }
impl Diagnostic {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self { span, message: message.into() }
    }
}
impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "bytes {}..{}: {}", self.span.start, self.span.end, self.message)
    }
}
impl std::error::Error for Diagnostic {}

pub fn compile(source: &str) -> Result<compiler::Program, Diagnostic> {
    let tokens = lexer::lex(source)?;
    let ast = parser::parse(tokens)?;
    compiler::compile(&ast)
}
pub fn run(source: &str, fuel: u64) -> Result<vm::Outcome, Diagnostic> {
    vm::execute(&compile(source)?, fuel)
}
