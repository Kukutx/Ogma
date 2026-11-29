use crate::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    Int(i64), Float(f64), Bool(bool), Char(char), String(String), Ident(String),
    IntTy, FloatTy, BoolTy, CharTy, StringTy, Let, Print, If, Else, While, Fn, Return, Import, Len, Extern,
    LBrace, RBrace, LParen, RParen, LBracket, RBracket, Semi, Assign, Comma, Colon, Arrow, Dot,
    Plus, Minus, Star, Slash, Percent, Bang, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Eof,
}
#[derive(Debug, Clone)]
pub struct Token { pub kind: Kind, pub span: Span }
pub fn lex(source: &str) -> Result<Vec<Token>, Diagnostic> {
    let b = source.as_bytes();
    let mut i = 0;
    let mut tokens = Vec::new();
    while i < b.len() {
        let start = i;
        let c = b[i]; i += 1;
        if c.is_ascii_whitespace() { continue; }
        if c == b'#' || (c == b'/' && b.get(i) == Some(&b'/')) {
            while i < b.len() && b[i] != b'\n' { i += 1; }
            continue;
        }
        let kind = match c {
            b'0'..=b'9' => {
                while b.get(i).is_some_and(u8::is_ascii_digit) { i += 1; }
                let float = b.get(i) == Some(&b'.');
                if float {
                    i += 1;
                    if !b.get(i).is_some_and(u8::is_ascii_digit) {
                        return Err(Diagnostic::new(Span { start, end: i }, "expected digits after decimal point"));
                    }
                    while b.get(i).is_some_and(u8::is_ascii_digit) { i += 1; }
                }
                let span = Span { start, end: i };
                if float {
                    let v: f64 = source[start..i].parse().map_err(|_| Diagnostic::new(span, "invalid float"))?;
                    if !v.is_finite() { return Err(Diagnostic::new(span, "non-finite float")); }
                    Kind::Float(v)
                } else {
                    Kind::Int(source[start..i].parse().map_err(|_| Diagnostic::new(span, "integer out of range"))?)
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                while b.get(i).is_some_and(|x| x.is_ascii_alphanumeric() || *x == b'_') { i += 1; }
                match &source[start..i] {
                    "int" => Kind::IntTy, "float" => Kind::FloatTy, "bool" => Kind::BoolTy,
                    "char" => Kind::CharTy, "string" => Kind::StringTy, "let" => Kind::Let, "print" => Kind::Print,
                    "if" => Kind::If, "else" => Kind::Else, "while" => Kind::While, "fn" => Kind::Fn, "extern" => Kind::Extern, "return" => Kind::Return, "import" => Kind::Import, "len" => Kind::Len,
                    "true" | "True" => Kind::Bool(true), "false" | "False" => Kind::Bool(false),
                    s => Kind::Ident(s.to_owned()),
                }
            }
            b'"' => {
                let mut value = String::new();
                loop {
                    let ch = source[i..].chars().next().ok_or_else(|| Diagnostic::new(Span { start, end: i }, "unterminated string"))?;
                    i += ch.len_utf8();
                    if ch == '"' { break; }
                    if ch == '\n' || ch == '\r' { return Err(Diagnostic::new(Span { start, end: i }, "newline in string")); }
                    let ch = if ch == '\\' {
                        let escaped = source[i..].chars().next().ok_or_else(|| Diagnostic::new(Span { start, end: i }, "unterminated escape"))?;
                        i += escaped.len_utf8();
                        match escaped { 'n' => '\n', 't' => '\t', 'r' => '\r', '0' => '\0', '\\' => '\\', '"' => '"', _ => return Err(Diagnostic::new(Span { start, end: i }, "unknown escape")) }
                    } else { ch };
                    value.push(ch);
                    if value.len() > crate::parser::MAX_STRING_BYTES { return Err(Diagnostic::new(Span { start, end: i }, "string size limit exceeded")); }
                }
                Kind::String(value)
            }
            b'\'' => {
                let v = source[i..].chars().next().ok_or_else(|| Diagnostic::new(Span { start, end: i }, "unterminated character"))?;
                i += v.len_utf8();
                let v = if v == '\\' {
                    let esc = source[i..].chars().next().ok_or_else(|| Diagnostic::new(Span { start, end: i }, "unterminated escape"))?;
                    i += esc.len_utf8();
                    match esc { 'n' => '\n', 't' => '\t', 'r' => '\r', '\\' => '\\', '\'' => '\'', _ => return Err(Diagnostic::new(Span { start, end: i }, "unknown escape")) }
                } else if v == '\'' || v == '\n' || v == '\r' {
                    return Err(Diagnostic::new(Span { start, end: i }, "invalid character literal"));
                } else { v };
                if b.get(i) != Some(&b'\'') { return Err(Diagnostic::new(Span { start, end: i }, "expected closing quote")); }
                i += 1; Kind::Char(v)
            }
            b'[' => Kind::LBracket, b']' => Kind::RBracket, b'{' => Kind::LBrace, b'}' => Kind::RBrace, b'(' => Kind::LParen, b')' => Kind::RParen,
            b';' => Kind::Semi, b'+' => Kind::Plus, b'-' if b.get(i) == Some(&b'>') => { i += 1; Kind::Arrow }, b'-' => Kind::Minus, b',' => Kind::Comma, b':' => Kind::Colon, b'.' => Kind::Dot, b'*' => Kind::Star,
            b'/' => Kind::Slash, b'%' => Kind::Percent,
            b'=' if b.get(i) == Some(&b'=') => { i += 1; Kind::Eq }
            b'!' if b.get(i) == Some(&b'=') => { i += 1; Kind::Ne }
            b'<' if b.get(i) == Some(&b'=') => { i += 1; Kind::Le }
            b'>' if b.get(i) == Some(&b'=') => { i += 1; Kind::Ge }
            b'&' if b.get(i) == Some(&b'&') => { i += 1; Kind::And }
            b'|' if b.get(i) == Some(&b'|') => { i += 1; Kind::Or }
            b'=' => Kind::Assign, b'!' => Kind::Bang, b'<' => Kind::Lt, b'>' => Kind::Gt,
            _ => return Err(Diagnostic::new(Span { start, end: start + source[start..].chars().next().unwrap().len_utf8() }, "unexpected character")),
        };
        tokens.push(Token { kind, span: Span { start, end: i } });
    }
    tokens.push(Token { kind: Kind::Eof, span: Span { start: i, end: i } });
    Ok(tokens)
}
