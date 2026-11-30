pub mod lexer;
pub mod parser;
pub use ogma_diagnostics::{Diagnostic, Span};

/// Per-source-unit limit shared by the lexer and all compiler facades.
pub const MAX_SOURCE_BYTES:usize=1024*1024;
// A source byte can introduce at most one token (including a synthetic
// separator consuming a newline gap); the final EOF needs one more slot.
pub const MAX_TOKENS:usize=MAX_SOURCE_BYTES+1;
