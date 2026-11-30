use crate::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    Int(i64), MinMagnitude, Float(f64), Bool(bool), Char(char), String(String), Ident(String),
    IntTy, FloatTy, BoolTy, CharTy, StringTy, Let, Mut, Print, If, Else, Match, While, For, In, Loop, Break, Continue, Fn, Return, Import, Len, Extern,
    LBrace, RBrace, LParen, RParen, LBracket, RBracket, Semi, Assign, Comma, Colon, Arrow, FatArrow, Dot, Range,
    Plus, Minus, Star, Slash, Percent, Bang, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Eof,
}
#[derive(Debug, Clone)]
pub struct Token { pub kind: Kind, pub span: Span }
pub fn lex(source: &str) -> Result<Vec<Token>, Diagnostic> {
    if source.len()>crate::MAX_SOURCE_BYTES{
        return Err(Diagnostic::new(Span{start:0,end:0},"source size limit exceeded"));
    }
    let b = source.as_bytes();
    let mut i = 0;
    let mut tokens:Vec<Token> = Vec::new();
    let mut groups=0usize;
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
                let float = b.get(i) == Some(&b'.') && b.get(i+1)!=Some(&b'.');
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
                    match source[start..i].parse::<i64>(){
                        Ok(n)=>Kind::Int(n),
                        Err(_) if &source[start..i]=="9223372036854775808"=>Kind::MinMagnitude,
                        Err(_)=>return Err(Diagnostic::new(span,"integer out of range")),
                    }
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                while b.get(i).is_some_and(|x| x.is_ascii_alphanumeric() || *x == b'_') { i += 1; }
                match &source[start..i] {
                    "int" => Kind::IntTy, "float" => Kind::FloatTy, "bool" => Kind::BoolTy,
                    "char" => Kind::CharTy, "string" => Kind::StringTy, "let" => Kind::Let, "mut"=>Kind::Mut, "for"=>Kind::For, "in"=>Kind::In, "loop"=>Kind::Loop, "break"=>Kind::Break, "continue"=>Kind::Continue, "print" => Kind::Print,
                    "if" => Kind::If, "match"=>Kind::Match, "else" => Kind::Else, "while" => Kind::While, "fn" => Kind::Fn, "extern" => Kind::Extern, "return" => Kind::Return, "import" => Kind::Import, "len" => Kind::Len,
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
            b';' => Kind::Semi, b'+' => Kind::Plus, b'-' if b.get(i) == Some(&b'>') => { i += 1; Kind::Arrow }, b'-' => Kind::Minus, b',' => Kind::Comma, b':' => Kind::Colon, b'.' if b.get(i)==Some(&b'.')=>{i+=1;Kind::Range}, b'.' => Kind::Dot, b'*' => Kind::Star,
            b'/' => Kind::Slash, b'%' => Kind::Percent,
            b'=' if b.get(i)==Some(&b'>')=>{i+=1;Kind::FatArrow}
            b'=' if b.get(i) == Some(&b'=') => { i += 1; Kind::Eq }
            b'!' if b.get(i) == Some(&b'=') => { i += 1; Kind::Ne }
            b'<' if b.get(i) == Some(&b'=') => { i += 1; Kind::Le }
            b'>' if b.get(i) == Some(&b'=') => { i += 1; Kind::Ge }
            b'&' if b.get(i) == Some(&b'&') => { i += 1; Kind::And }
            b'|' if b.get(i) == Some(&b'|') => { i += 1; Kind::Or }
            b'=' => Kind::Assign, b'!' => Kind::Bang, b'<' => Kind::Lt, b'>' => Kind::Gt,
            _ => return Err(Diagnostic::new(Span { start, end: start + source[start..].chars().next().unwrap().len_utf8() }, "unexpected character")),
        };
        // Newline terminates a complete statement outside parentheses/brackets.
        // Operators and a following block opener continue the previous line.
        if groups==0 {
            if let Some(last)=tokens.last(){
                if ends_statement(&last.kind)&&!continues_statement(&kind)&&b[last.span.end..start].contains(&b'\n'){
                    let end=last.span.end;
                    tokens.push(Token{kind:Kind::Semi,span:Span{start:end,end}});
                }
            }
        }
        match kind{Kind::LParen|Kind::LBracket=>groups+=1,Kind::RParen|Kind::RBracket=>groups=groups.saturating_sub(1),_=>{}}
        tokens.push(Token { kind, span: Span { start, end: i } });
    }
    tokens.push(Token { kind: Kind::Eof, span: Span { start: i, end: i } });
    Ok(tokens)
}

fn ends_statement(k:&Kind)->bool{
    matches!(k,Kind::Int(_)|Kind::MinMagnitude|Kind::Float(_)|Kind::Bool(_)|Kind::Char(_)|Kind::String(_)|Kind::Ident(_)|Kind::RParen|Kind::RBracket|Kind::RBrace|Kind::IntTy|Kind::FloatTy|Kind::BoolTy|Kind::CharTy|Kind::StringTy|Kind::Break|Kind::Continue)
}
fn continues_statement(k:&Kind)->bool{
    matches!(k,Kind::Semi|Kind::RBrace|Kind::LBrace|Kind::Else|Kind::Comma|Kind::Colon|Kind::Assign|Kind::Arrow|Kind::FatArrow|Kind::Dot|Kind::Range|Kind::Plus|Kind::Minus|Kind::Star|Kind::Slash|Kind::Percent|Kind::Eq|Kind::Ne|Kind::Lt|Kind::Le|Kind::Gt|Kind::Ge|Kind::And|Kind::Or)
}

#[cfg(test)]
mod input_limit_tests{
    use super::*;
    #[test]fn lexer_enforces_source_limit_before_scanning(){
        let source=" ".repeat(crate::MAX_SOURCE_BYTES);
        assert_eq!(lex(&source).unwrap().len(),1);
        assert!(lex(&(source+" ")).unwrap_err().message.contains("source size limit"));
    }
}
