use crate::{Diagnostic, Span};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Type { Int, Float, Bool, Char, String, Array(Scalar), NestedArray(Scalar,ArrayRank) }
pub const MAX_ARRAY_RANK:u8=8;
// The private field prevents construction of noncanonical nested ranks.
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct ArrayRank(u8);
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Scalar{Int,Float,Bool,Char,String}
impl Scalar{
    pub fn ty(self)->Type{match self{Self::Int=>Type::Int,Self::Float=>Type::Float,Self::Bool=>Type::Bool,Self::Char=>Type::Char,Self::String=>Type::String}}
}
impl Type{
    pub fn scalar(self)->Option<Scalar>{let (base,rank)=self.base_rank();(rank==0).then_some(base)}
    pub fn base_rank(self)->(Scalar,u8){
        match self{
            Self::Int=>(Scalar::Int,0),Self::Float=>(Scalar::Float,0),Self::Bool=>(Scalar::Bool,0),
            Self::Char=>(Scalar::Char,0),Self::String=>(Scalar::String,0),
            Self::Array(s)=>(s,1),Self::NestedArray(s,r)=>(s,r.0),
        }
    }
    pub fn from_rank(base:Scalar,rank:u8)->Option<Self>{
        Some(match rank{0=>base.ty(),1=>Self::Array(base),2..=MAX_ARRAY_RANK=>Self::NestedArray(base,ArrayRank(rank)),_=>return None})
    }
    pub fn array_of(element:Self)->Option<Self>{
        let (base,rank)=element.base_rank();Self::from_rank(base,rank+1)
    }
    pub fn array_element(self)->Option<Self>{
        let (base,rank)=self.base_rank();Self::from_rank(base,rank.checked_sub(1)?)
    }
}
pub const MAX_ARRAY_ELEMENTS:usize=1024;
// Bound the logical expansion as well as each physical backing array.
pub const MAX_LOGICAL_ARRAY_ELEMENTS:usize=1_048_576;
const MAX_ARRAY_STRING_BYTES:usize=MAX_ARRAY_ELEMENTS*MAX_STRING_BYTES;
#[derive(Debug,Clone,PartialEq)]
pub struct Array{element:Type,values:std::sync::Arc<[Value]>,string_bytes:usize,logical_elements:usize}
impl Array{
    pub fn new(element:Scalar,values:Vec<Value>)->Result<Self,&'static str>{
        Self::from_values(element.ty(),values)
    }
    pub fn from_values(element:Type,values:Vec<Value>)->Result<Self,&'static str>{
        Type::array_of(element).ok_or("array nesting limit exceeded")?;
        if values.len()>MAX_ARRAY_ELEMENTS{return Err("array length limit exceeded");}
        let mut string_bytes=0usize;
        let mut logical_elements=values.len();
        for value in &values{
            if value.ty()!=element{return Err("array element type mismatch");}
            match value{
                Value::Float(x) if !x.is_finite()=>return Err("non-finite array element"),
                Value::String(s)=>{
                    if s.len()>MAX_STRING_BYTES{return Err("array string too large");}
                }
                Value::Array(a)=>{
                    logical_elements=logical_elements.checked_add(a.logical_elements)
                        .filter(|n|*n<=MAX_LOGICAL_ARRAY_ELEMENTS).ok_or("logical array size limit exceeded")?;
                }
                _=>{}
            }
            string_bytes=string_bytes.checked_add(value.string_bytes())
                .filter(|n|*n<=MAX_ARRAY_STRING_BYTES).ok_or("array string size limit exceeded")?;
        }
        Ok(Self{element,values:values.into(),string_bytes,logical_elements})
    }
    /// Base scalar type (unchanged for rank-one arrays).
    pub fn element(&self)->Scalar{self.element.base_rank().0}
    /// Exact immediate element type, including nested array rank.
    pub fn element_type(&self)->Type{self.element}
    pub fn ty(&self)->Type{Type::array_of(self.element).expect("validated array type")}
    pub fn values(&self)->&[Value]{&self.values}
    /// Cached logical string size, counting repeated elements separately.
    pub fn string_bytes(&self)->usize{self.string_bytes}
    pub fn logical_elements(&self)->usize{self.logical_elements}
}
pub const MAX_STRING_BYTES: usize = 65_536;
#[derive(Debug, Clone, PartialEq)]
pub enum Value { Int(i64), Float(f64), Bool(bool), Char(char), String(std::sync::Arc<str>), Array(Array) }
impl Value {
    pub fn string_bytes(&self)->usize { match self{Self::String(s)=>s.len(),Self::Array(a)=>a.string_bytes(),_=>0} }
    pub fn ty(&self) -> Type { match self { Self::Int(_) => Type::Int, Self::Float(_) => Type::Float, Self::Bool(_) => Type::Bool, Self::Char(_) => Type::Char, Self::String(_) => Type::String, Self::Array(a)=>a.ty() } }
}
impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self { Self::Int(x) => write!(f,"{x}"), Self::Float(x) => write!(f,"{x}"), Self::Bool(x) => write!(f,"{x}"), Self::Char(x) => write!(f,"{x}"), Self::String(x) => write!(f,"{x}"), Self::Array(a)=>{write!(f,"[")?;for (i,v) in a.values().iter().enumerate(){if i!=0{write!(f,", ")?;}write!(f,"{v}")?;}write!(f,"]")} }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op { Add, Sub, Mul, Div, Rem, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Neg, Not }
#[derive(Debug, Clone)]
pub struct Expr { pub kind: ExprKind, pub span: Span, height:u16 }
impl Expr{
    /// Constructs a bounded tree; direct AST mutation by trusted callers must
    /// preserve the height invariant.
    pub fn new(kind:ExprKind,span:Span)->Result<Self,Diagnostic>{
        let child=match &kind{
            ExprKind::Literal(_)|ExprKind::Name(_)=>0,
            ExprKind::Unary(_,e)|ExprKind::Length(e)=>e.height,
            ExprKind::Binary(_,a,b)|ExprKind::Index(a,b)=>a.height.max(b.height),
            ExprKind::Conditional(c,a,b)=>c.height.max(a.height).max(b.height),
            ExprKind::Match(subject,arms)=>subject.height.max(arms.iter().map(|(_,e)|e.height).max().unwrap_or(0)),
            ExprKind::Call(_,args)|ExprKind::Array(args)=>args.iter().map(|e|e.height).max().unwrap_or(0),
        };
        let height=child.checked_add(1).filter(|n|*n<=128).ok_or_else(||Diagnostic::new(span,"expression tree depth limit exceeded"))?;
        Ok(Self{kind,span,height})
    }
}
#[derive(Debug, Clone)]
pub enum ExprKind { Literal(Value), Name(String), Call(String, Vec<Expr>), Array(Vec<Expr>), Index(Box<Expr>,Box<Expr>), Length(Box<Expr>), Conditional(Box<Expr>,Box<Expr>,Box<Expr>), Match(Box<Expr>,Vec<(Pattern,Expr)>), Unary(Op, Box<Expr>), Binary(Op, Box<Expr>, Box<Expr>) }
#[derive(Debug,Clone,PartialEq)]
pub enum Pattern{Literal(Value),Wildcard}
#[derive(Debug, Clone)]
pub struct Stmt { pub kind: StmtKind, pub span: Span }
#[derive(Debug, Clone)]
pub enum StmtKind {
    Declare(bool, Option<Type>, String, Option<Expr>), Assign(String, Expr), Print(Expr), Expr(Expr),
    Function(String, Vec<(String, Type)>, Type, Box<Stmt>), Return(Expr), Import(String), External(String,Vec<(String,Type)>,Type),
    Block(Vec<Stmt>), If(Expr, Box<Stmt>, Option<Box<Stmt>>), While(Expr, Box<Stmt>), For(String,Expr,Expr,Box<Stmt>), Loop(Box<Stmt>), Break, Continue,
}
pub fn parse(tokens: Vec<Token>) -> Result<Vec<Stmt>, Diagnostic> {
    validate_tokens(&tokens,crate::MAX_TOKENS,crate::MAX_SOURCE_BYTES)?;
    let mut p = Parser { tokens, i: 0, depth: 0 };
    let mut stmts = Vec::new();
    while !p.at(&Kind::Eof) { if !p.eat(&Kind::Semi){stmts.push(p.statement()?);} }
    Ok(stmts)
}
fn validate_tokens(tokens:&[Token],max_tokens:usize,max_text:usize)->Result<(),Diagnostic>{
    if tokens.len()>max_tokens{return Err(Diagnostic::new(Span{start:0,end:0},"token count limit exceeded"));}
    if !matches!(tokens.last().map(|t| &t.kind), Some(Kind::Eof)) {
        return Err(Diagnostic::new(Span { start: 0, end: 0 }, "missing EOF token"));
    }
    if tokens[..tokens.len()-1].iter().any(|t|matches!(t.kind,Kind::Eof)){
        return Err(Diagnostic::new(Span{start:0,end:0},"unexpected early EOF token"));
    }
    // Public callers can construct tokens without using the lexer. Reject
    // invalid scalar literals and source spans before creating an AST.
    let mut previous_end=0;
    let mut remaining=max_text;
    for token in tokens{
        if token.span.start<previous_end||token.span.start>token.span.end||token.span.end>u32::MAX as usize{
            return Err(Diagnostic::new(token.span,"invalid token span"));
        }
        previous_end=token.span.end;
        match &token.kind{
            Kind::Float(v) if !v.is_finite()=>return Err(Diagnostic::new(token.span,"non-finite float")),
            Kind::String(v) if v.len()>MAX_STRING_BYTES=>return Err(Diagnostic::new(token.span,"string size limit exceeded")),
            Kind::String(v)|Kind::Ident(v)=>{
                remaining=remaining.checked_sub(v.len()).ok_or_else(||Diagnostic::new(token.span,"token text budget exceeded"))?;
                if matches!(token.kind,Kind::Ident(_)){
                    let mut bytes=v.bytes();
                    if !bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')||
                        !bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_'){
                        return Err(Diagnostic::new(token.span,"invalid identifier token"));
                    }
                }
            }
            _=>{}
        }
    }
    Ok(())
}
struct Parser { tokens: Vec<Token>, i: usize, depth: u16 }
impl Parser {
    fn current(&self) -> &Token { &self.tokens[self.i] }
    fn at(&self, kind: &Kind) -> bool { std::mem::discriminant(&self.current().kind) == std::mem::discriminant(kind) }
    fn next(&mut self) -> Token {
        // Move owned token text rather than copy it. Preserve the previous
        // token's discriminant and span for statement-tail detection.
        let token=&mut self.tokens[self.i];
        let kind=match &mut token.kind{
            Kind::Ident(name)=>Kind::Ident(std::mem::take(name)),
            Kind::String(value)=>Kind::String(std::mem::take(value)),
            other=>other.clone(),
        };
        let t=Token{kind,span:token.span};
        if self.i + 1 < self.tokens.len() { self.i += 1; }
        t
    }
    fn eat(&mut self, kind: &Kind) -> bool { if self.at(kind) { self.next(); true } else { false } }
    fn expect(&mut self, kind: &Kind) -> Result<Token, Diagnostic> {
        if self.at(kind) { Ok(self.next()) } else { Err(Diagnostic::new(self.current().span, format!("expected {kind:?}"))) }
    }
    fn end_statement(&mut self)->Result<usize,Diagnostic>{
        if self.at(&Kind::Semi){return Ok(self.next().span.end);}
        if self.at(&Kind::RBrace)||self.at(&Kind::Eof){return Ok(self.tokens[self.i.saturating_sub(1)].span.end);}
        Err(Diagnostic::new(self.current().span,"expected newline or semicolon"))
    }
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, Diagnostic>) -> Result<T, Diagnostic> {
        if self.depth >= 128 { return Err(Diagnostic::new(self.current().span, "nesting limit exceeded")); }
        self.depth += 1; let result = f(self); self.depth -= 1; result
    }
    fn statement(&mut self) -> Result<Stmt, Diagnostic> { self.nested(Self::statement_inner) }
    fn block(&mut self) -> Result<Stmt, Diagnostic> {self.block_with_tail(false)}
    fn block_with_tail(&mut self,tail:bool) -> Result<Stmt, Diagnostic> {
        let start = self.expect(&Kind::LBrace)?.span.start;
        let mut stmts = Vec::new();
        while !self.at(&Kind::RBrace) {
            if self.at(&Kind::Eof) { return Err(Diagnostic::new(self.current().span, "unclosed block")); }
            if !self.eat(&Kind::Semi){
                let mut stmt=self.statement()?;
                if tail&&self.at(&Kind::RBrace)&&!matches!(self.tokens[self.i-1].kind,Kind::Semi){
                    if let StmtKind::Expr(e)=stmt.kind{stmt.kind=StmtKind::Return(e);}
                }
                stmts.push(stmt);
            }
        }
        let end = self.next().span.end;
        Ok(Stmt { kind: StmtKind::Block(stmts), span: Span { start, end } })
    }
    fn name(&mut self) -> Result<String, Diagnostic> {
        let t = self.next();
        if let Kind::Ident(n) = t.kind { Ok(n) } else { Err(Diagnostic::new(t.span, "expected name")) }
    }
    fn ty(&mut self) -> Result<Type, Diagnostic> {
        let t = self.next();
        let scalar=match t.kind { Kind::IntTy=>Scalar::Int,Kind::FloatTy=>Scalar::Float,Kind::BoolTy=>Scalar::Bool,Kind::CharTy=>Scalar::Char,Kind::StringTy=>Scalar::String,_=>return Err(Diagnostic::new(t.span,"expected type")) };
        let mut rank=0;
        while self.eat(&Kind::LBracket){
            self.expect(&Kind::RBracket)?;
            rank+=1;
            if rank>MAX_ARRAY_RANK{return Err(Diagnostic::new(self.current().span,"array nesting limit exceeded"));}
        }
        Type::from_rank(scalar,rank).ok_or_else(||Diagnostic::new(self.current().span,"invalid array type"))
    }
    fn statement_inner(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.current().span.start;
        if self.at(&Kind::LBrace) { return self.block(); }
        let kind = match &self.current().kind {
            Kind::Import => { self.next(); StmtKind::Import(self.name()?) }
            Kind::Fn | Kind::Extern => {
                let external=self.eat(&Kind::Extern);
                self.expect(&Kind::Fn)?; let name = self.name()?; self.expect(&Kind::LParen)?;
                let mut params = Vec::new();
                if !self.at(&Kind::RParen) {
                    loop {
                        if params.len() >= 128 { return Err(Diagnostic::new(self.current().span, "too many parameters")); }
                        let n = self.name()?; self.expect(&Kind::Colon)?; let ty = self.ty()?;
                        params.push((n, ty));
                        if !self.eat(&Kind::Comma)||self.at(&Kind::RParen) { break; }
                    }
                }
                self.expect(&Kind::RParen)?; self.expect(&Kind::Arrow)?;
                let result=self.ty()?;
                if external{
                    let end=self.end_statement()?;
                    return Ok(Stmt{span:Span{start,end},kind:StmtKind::External(name,params,result)});
                }
                let body=if self.eat(&Kind::Assign){
                    let e=self.expr(0)?;let end=self.end_statement()?;
                    Box::new(Stmt{span:Span{start:e.span.start,end},kind:StmtKind::Return(e)})
                }else{Box::new(self.block_with_tail(true)?)};
                return Ok(Stmt { span: Span { start, end: body.span.end }, kind: StmtKind::Function(name, params, result, body) });
            }
            Kind::Return => { self.next(); StmtKind::Return(self.expr(0)?) }
            Kind::If => {
                self.next(); let condition = self.expr(0)?;
                let yes = Box::new(self.block()?);
                let no = if self.eat(&Kind::Else) { Some(Box::new(if self.at(&Kind::If){self.statement()?}else{self.block()?})) } else { None };
                return Ok(Stmt { span: Span { start, end: no.as_ref().map_or(yes.span.end, |s| s.span.end) }, kind: StmtKind::If(condition, yes, no) });
            }
            Kind::While => {
                self.next(); let condition = self.expr(0)?;
                let body = Box::new(self.block()?);
                return Ok(Stmt { span: Span { start, end: body.span.end }, kind: StmtKind::While(condition, body) });
            }
            Kind::For=>{
                self.next();let name=self.name()?;self.expect(&Kind::In)?;
                let low=self.expr(0)?;self.expect(&Kind::Range)?;let high=self.expr(0)?;
                let body=Box::new(self.block()?);return Ok(Stmt{span:Span{start,end:body.span.end},kind:StmtKind::For(name,low,high,body)});
            }
            Kind::Loop=>{
                self.next();let body=Box::new(self.block()?);
                return Ok(Stmt{span:Span{start,end:body.span.end},kind:StmtKind::Loop(body)});
            }
            Kind::Break=>{self.next();StmtKind::Break}
            Kind::Continue=>{self.next();StmtKind::Continue}
            Kind::Let=>{
                self.next();let mutable=self.eat(&Kind::Mut);let name=self.name()?;
                let ty=if self.eat(&Kind::Colon){Some(self.ty()?)}else{None};
                let init=if self.eat(&Kind::Assign){Some(self.expr(0)?)}else{None};
                StmtKind::Declare(mutable,ty,name,init)
            }
            Kind::Print => { self.next(); self.expect(&Kind::LParen)?; let e = self.expr(0)?; self.expect(&Kind::RParen)?; StmtKind::Print(e) }
            Kind::Ident(_) if matches!(self.tokens.get(self.i + 1).map(|t| &t.kind), Some(Kind::Assign)) => {
                let name=self.name()?; self.next(); StmtKind::Assign(name, self.expr(0)?)
            }
            _ => StmtKind::Expr(self.expr(0)?),
        };
        let end = self.end_statement()?;
        Ok(Stmt { kind, span: Span { start, end } })
    }
    fn expression_block(&mut self)->Result<(Expr,usize),Diagnostic>{
        self.expect(&Kind::LBrace)?;
        let value=self.expr(0)?;
        let end=self.expect(&Kind::RBrace)?.span.end;
        Ok((value,end))
    }
    fn conditional(&mut self,start:usize)->Result<Expr,Diagnostic>{
        let condition=self.expr(0)?;
        let (yes,_)=self.expression_block()?;
        self.expect(&Kind::Else)?;
        let (no,end)=if self.at(&Kind::If){
            let next=self.next().span.start;
            let no=self.nested(|p|p.conditional(next))?;let end=no.span.end;(no,end)
        }else{self.expression_block()?};
        Expr::new(ExprKind::Conditional(Box::new(condition),Box::new(yes),Box::new(no)),Span{start,end})
    }
    fn pattern(&mut self)->Result<Pattern,Diagnostic>{
        let tok=self.next();
        let value=match tok.kind{
            Kind::Ident(n) if n=="_"=>return Ok(Pattern::Wildcard),
            Kind::Int(n)=>Value::Int(n),
            Kind::Bool(n)=>Value::Bool(n),
            Kind::Char(n)=>Value::Char(n),
            Kind::String(n)=>Value::String(n.into()),
            Kind::Minus=>{let next=self.next();match next.kind{
                Kind::MinMagnitude=>Value::Int(i64::MIN),
                Kind::Int(n)=>Value::Int(n.checked_neg().ok_or_else(||Diagnostic::new(next.span,"integer pattern out of range"))?),
                _=>return Err(Diagnostic::new(next.span,"expected integer pattern")),
            }},
            _=>return Err(Diagnostic::new(tok.span,"expected scalar literal or wildcard pattern")),
        };
        Ok(Pattern::Literal(value))
    }
    fn match_expr(&mut self,start:usize)->Result<Expr,Diagnostic>{
        let subject=self.expr(0)?;
        self.expect(&Kind::LBrace)?;
        let mut arms=Vec::new();
        while !self.at(&Kind::RBrace){
            if arms.len()>=128{return Err(Diagnostic::new(self.current().span,"match arm limit exceeded"));}
            let pattern=self.pattern()?;self.expect(&Kind::FatArrow)?;
            let value=self.expr(0)?;
            arms.push((pattern,value));
            if self.at(&Kind::RBrace){break;}
            if !self.eat(&Kind::Comma)&&!self.eat(&Kind::Semi){
                return Err(Diagnostic::new(self.current().span,"expected comma or newline between match arms"));
            }
            while self.eat(&Kind::Semi){}
        }
        let end=self.expect(&Kind::RBrace)?.span.end;
        if arms.is_empty(){return Err(Diagnostic::new(Span{start,end},"match requires at least one arm"));}
        Expr::new(ExprKind::Match(Box::new(subject),arms),Span{start,end})
    }
    fn expr(&mut self, min: u8) -> Result<Expr, Diagnostic> { self.nested(|p| p.expr_inner(min)) }
    fn expr_inner(&mut self, min: u8) -> Result<Expr, Diagnostic> {
        let tok = self.next();
        let kind = match tok.kind {
            Kind::Int(v) => ExprKind::Literal(Value::Int(v)), Kind::Float(v) => ExprKind::Literal(Value::Float(v)),
            Kind::Bool(v) => ExprKind::Literal(Value::Bool(v)), Kind::Char(v) => ExprKind::Literal(Value::Char(v)), Kind::String(v) => ExprKind::Literal(Value::String(v.into())),
            Kind::If=>{let e=self.conditional(tok.span.start)?;return self.binary_tail(e,min);}
            Kind::Match=>{let e=self.match_expr(tok.span.start)?;return self.binary_tail(e,min);}
            Kind::Minus if self.at(&Kind::MinMagnitude)=>{let end=self.next().span.end;let e=Expr::new(ExprKind::Literal(Value::Int(i64::MIN)),Span{start:tok.span.start,end})?;return self.binary_tail(e,min);}
            Kind::MinMagnitude=>return Err(Diagnostic::new(tok.span,"integer out of range")),
            Kind::LBracket => {
                let mut values=Vec::new();
                if self.at(&Kind::RBracket){return Err(Diagnostic::new(tok.span,"empty array literal requires a typed declaration"));}
                loop{
                    if values.len()>=MAX_ARRAY_ELEMENTS{return Err(Diagnostic::new(tok.span,"array length limit exceeded"));}
                    values.push(self.expr(0)?);
                    if !self.eat(&Kind::Comma)||self.at(&Kind::RBracket){break;}
                }
                let end=self.expect(&Kind::RBracket)?.span.end;
                return self.binary_tail(Expr::new(ExprKind::Array(values),Span{start:tok.span.start,end})?,min);
            }
            Kind::Len => {
                self.expect(&Kind::LParen)?;let inner=self.expr(0)?;let end=self.expect(&Kind::RParen)?.span.end;
                return self.binary_tail(Expr::new(ExprKind::Length(Box::new(inner)),Span{start:tok.span.start,end})?,min);
            }
            Kind::Ident(mut v) => {
                let qualified=self.eat(&Kind::Dot);
                if qualified { v.push('.'); v.push_str(&self.name()?); }
                if self.eat(&Kind::LParen) {
                    let mut args = Vec::new();
                    if !self.at(&Kind::RParen) {
                        loop {
                            if args.len() >= 128 { return Err(Diagnostic::new(self.current().span, "too many arguments")); }
                            args.push(self.expr(0)?);
                            if !self.eat(&Kind::Comma)||self.at(&Kind::RParen) { break; }
                        }
                    }
                    let end = self.expect(&Kind::RParen)?.span.end;
                    return self.binary_tail(Expr::new(ExprKind::Call(v,args),Span{start:tok.span.start,end})?, min);
                }
                if qualified { return Err(Diagnostic::new(tok.span,"qualified names must be called")); }
                ExprKind::Name(v)
            },
            Kind::Minus | Kind::Bang => {
                let op = if tok.kind == Kind::Minus { Op::Neg } else { Op::Not };
                let e = self.expr(7)?; let span = Span { start: tok.span.start, end: e.span.end };
                let lhs = Expr::new(ExprKind::Unary(op,Box::new(e)),span)?;
                return self.binary_tail(lhs, min);
            }
            Kind::LParen => {
                let mut e = self.expr(0)?; let end = self.expect(&Kind::RParen)?.span.end;
                e.span = Span { start: tok.span.start, end };
                return self.binary_tail(e, min);
            }
            _ => return Err(Diagnostic::new(tok.span, "expected expression")),
        };
        let lhs = Expr::new(kind,tok.span)?;
        self.binary_tail(lhs, min)
    }
    fn binary_tail(&mut self, mut lhs: Expr, min: u8) -> Result<Expr, Diagnostic> {
        let mut count = 0;
        loop {
            if self.eat(&Kind::LBracket){
                count+=1;if count>128{return Err(Diagnostic::new(lhs.span,"expression chain too long"));}
                let index=self.expr(0)?;let end=self.expect(&Kind::RBracket)?.span.end;let start=lhs.span.start;
                lhs=Expr::new(ExprKind::Index(Box::new(lhs),Box::new(index)),Span{start,end})?;continue;
            }
            let Some((op,precedence))=binary(&self.current().kind)else{break;};
            if precedence < min { break; }
            count += 1;
            if count > 128 { return Err(Diagnostic::new(self.current().span, "expression chain too long")); }
            self.next();
            let rhs = self.expr(precedence + 1)?;
            let span = Span { start: lhs.span.start, end: rhs.span.end };
            lhs = Expr::new(ExprKind::Binary(op,Box::new(lhs),Box::new(rhs)),span)?;
        }
        Ok(lhs)
    }
}
fn binary(k: &Kind) -> Option<(Op, u8)> {
    Some(match k {
        Kind::Or => (Op::Or, 1), Kind::And => (Op::And, 2),
        Kind::Eq => (Op::Eq, 3), Kind::Ne => (Op::Ne, 3),
        Kind::Lt => (Op::Lt, 4), Kind::Le => (Op::Le, 4), Kind::Gt => (Op::Gt, 4), Kind::Ge => (Op::Ge, 4),
        Kind::Plus => (Op::Add, 5), Kind::Minus => (Op::Sub, 5),
        Kind::Star => (Op::Mul, 6), Kind::Slash => (Op::Div, 6), Kind::Percent => (Op::Rem, 6), _ => return None,
    })
}


#[cfg(test)]
mod token_boundary_tests{
    use super::*;
    fn token(kind:Kind)->Token{Token{kind,span:Span{start:0,end:0}}}
    #[test]fn raw_token_literals_are_checked_without_panicking(){
        let mut tokens=crate::lexer::lex("print(match 0 { -1 => 1, _ => 0 });").unwrap();
        let bad=tokens.iter_mut().find(|t|matches!(t.kind,Kind::Int(1))).unwrap();
        bad.kind=Kind::Int(i64::MIN);
        assert!(parse(tokens).unwrap_err().message.contains("integer pattern out of range"));
        for kind in [Kind::Float(f64::NAN),Kind::Float(f64::INFINITY),Kind::String("x".repeat(MAX_STRING_BYTES+1))]{
            assert!(parse(vec![token(kind),token(Kind::Eof)]).is_err());
        }
        let mut t=token(Kind::Int(1));t.span=Span{start:2,end:1};
        assert!(parse(vec![t,token(Kind::Eof)]).unwrap_err().message.contains("token span"));
    }
    #[test]fn public_token_boundary_enforces_count_and_aggregate_text(){
        let tokens=vec![token(Kind::Ident("abc".into())),token(Kind::String("de".into())),token(Kind::Eof)];
        assert!(validate_tokens(&tokens,3,5).is_ok());
        assert!(validate_tokens(&tokens,2,5).unwrap_err().message.contains("token count"));
        assert!(validate_tokens(&tokens,3,4).unwrap_err().message.contains("token text"));
        let mut oversized=Vec::new();
        for _ in 0..17{oversized.push(token(Kind::String("x".repeat(MAX_STRING_BYTES))));}
        oversized.push(token(Kind::Eof));
        assert!(parse(oversized).unwrap_err().message.contains("token text"));
        for name in ["","a.b","0name","é"]{
            assert!(parse(vec![token(Kind::Ident(name.into())),token(Kind::Eof)]).unwrap_err().message.contains("invalid identifier"));
        }
        // Linked sources relocate spans into an aggregate source map. The
        // per-unit limit applies to token content, not absolute offsets.
        let mut shifted=crate::lexer::lex("print(1);").unwrap();
        for t in &mut shifted{t.span.start+=2*crate::MAX_SOURCE_BYTES;t.span.end+=2*crate::MAX_SOURCE_BYTES;}
        assert!(parse(shifted).is_ok());
    }
    #[test]fn raw_token_spans_must_be_monotone_and_nonoverlapping(){
        let mut tokens=crate::lexer::lex("print(1+2);").unwrap();
        let original=tokens.clone();
        let i=tokens.iter().position(|t|matches!(t.kind,Kind::Int(2))).unwrap();
        tokens[i].span=Span{start:0,end:1};
        assert!(parse(tokens).unwrap_err().message.contains("invalid token span"));
        let mut tokens=original;
        tokens[i].span.start=tokens[i-1].span.start;
        assert!(parse(tokens).unwrap_err().message.contains("invalid token span"));
        assert!(parse(crate::lexer::lex("print(1)\nprint(2)").unwrap()).is_ok());
    }
    #[test]fn moving_token_text_preserves_function_tail_and_assignment(){
        let ast=parse(crate::lexer::lex("fn f()->string { let mut value=\"first\"; value=\"second\"; value }").unwrap()).unwrap();
        let StmtKind::Function(_,_,_,body)=&ast[0].kind else{panic!("expected function")};
        let StmtKind::Block(items)=&body.kind else{panic!("expected block")};
        assert!(matches!(&items[1].kind,StmtKind::Assign(name,e) if name=="value"&&matches!(&e.kind,ExprKind::Literal(Value::String(s)) if s.as_ref()=="second")));
        assert!(matches!(&items[2].kind,StmtKind::Return(e) if matches!(&e.kind,ExprKind::Name(n) if n=="value")));
        let ast=parse(crate::lexer::lex("fn f()->int { -9223372036854775808 }").unwrap()).unwrap();
        assert_eq!(ast.len(),1);
    }
}
