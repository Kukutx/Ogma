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


pub mod source_map;
