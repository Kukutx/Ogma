use std::collections::HashMap;
use crate::{Diagnostic, Span};
use crate::parser::{Expr, ExprKind, Op, Stmt, StmtKind, Type, Value};

#[derive(Debug, Clone, Copy)]
pub enum Instruction { Push(Value), Load(usize), Store(usize), Promote, Unary(Op), Binary(Op), Jump(usize), JumpFalse(usize), Pop, Print, Halt }
#[derive(Debug, Clone)]
pub struct Located { pub instruction: Instruction, pub span: Span }
#[derive(Debug, Clone)]
pub struct Program { pub(crate) code: Vec<Located>, pub(crate) slots: usize }
impl Program { pub fn instructions(&self) -> &[Located] { &self.code } pub fn slot_count(&self) -> usize { self.slots } }
pub fn compile(stmts: &[Stmt]) -> Result<Program, Diagnostic> {
    let mut c = Compiler { code: Vec::new(), scopes: vec![HashMap::new()], slots: 0 };
    for stmt in stmts { c.stmt(stmt)?; }
    let span = stmts.last().map_or(Span { start: 0, end: 0 }, |s| s.span);
    c.emit(Instruction::Halt, span);
    Ok(Program { code: c.code, slots: c.slots })
}
struct Compiler { code: Vec<Located>, scopes: Vec<HashMap<String, (usize, Type)>>, slots: usize }
impl Compiler {
    fn emit(&mut self, instruction: Instruction, span: Span) -> usize {
        let i = self.code.len(); self.code.push(Located { instruction, span }); i
    }
    fn patch(&mut self, i: usize) {
        let target = self.code.len();
        self.code[i].instruction = match self.code[i].instruction {
            Instruction::Jump(_) => Instruction::Jump(target),
            Instruction::JumpFalse(_) => Instruction::JumpFalse(target),
            _ => unreachable!("internal compiler jump patch"),
        };
    }
    fn lookup(&self, name: &str, span: Span) -> Result<(usize, Type), Diagnostic> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied()).ok_or_else(|| Diagnostic::new(span, format!("undefined variable {name}")))
    }
    fn coerce(&mut self, from: Type, to: Type, span: Span) -> Result<(), Diagnostic> {
        if from == to { Ok(()) }
        else if from == Type::Int && to == Type::Float { self.emit(Instruction::Promote, span); Ok(()) }
        else { Err(Diagnostic::new(span, format!("cannot assign {from:?} to {to:?}"))) }
    }
    fn stmt(&mut self, s: &Stmt) -> Result<(), Diagnostic> {
        use Instruction::*;
        match &s.kind {
            StmtKind::Declare(ty, name, init) => {
                if self.scopes.last().unwrap().contains_key(name) { return Err(Diagnostic::new(s.span, format!("duplicate variable {name}"))); }
                let actual = if let Some(e) = init { self.expr(e)? } else {
                    let ty = ty.ok_or_else(|| Diagnostic::new(s.span, "let requires an initializer"))?;
                    let v = match ty { Type::Int => Value::Int(0), Type::Float => Value::Float(0.0), Type::Bool => Value::Bool(false), Type::Char => Value::Char('\0') };
                    self.emit(Push(v), s.span); ty
                };
                let target = ty.unwrap_or(actual);
                self.coerce(actual, target, s.span)?;
                let slot = self.slots; self.slots += 1;
                self.scopes.last_mut().unwrap().insert(name.clone(), (slot, target));
                self.emit(Store(slot), s.span);
            }
            StmtKind::Assign(name, e) => {
                let (slot, ty) = self.lookup(name, s.span)?;
                let from = self.expr(e)?; self.coerce(from, ty, e.span)?; self.emit(Store(slot), s.span);
            }
            StmtKind::Print(e) => { self.expr(e)?; self.emit(Print, s.span); }
            StmtKind::Expr(e) => { self.expr(e)?; self.emit(Pop, s.span); }
            StmtKind::Block(stmts) => {
                self.scopes.push(HashMap::new());
                for stmt in stmts { self.stmt(stmt)?; }
                self.scopes.pop();
            }
            StmtKind::If(cond, yes, no) => {
                self.condition(cond)?;
                let jf = self.emit(JumpFalse(0), cond.span);
                self.stmt(yes)?;
                if let Some(no) = no {
                    let end = self.emit(Jump(0), s.span); self.patch(jf); self.stmt(no)?; self.patch(end);
                } else { self.patch(jf); }
            }
            StmtKind::While(cond, body) => {
                let start = self.code.len(); self.condition(cond)?;
                let end = self.emit(JumpFalse(0), cond.span); self.stmt(body)?;
                self.emit(Jump(start), s.span); self.patch(end);
            }
        }
        Ok(())
    }
    fn condition(&mut self, e: &Expr) -> Result<(), Diagnostic> {
        if self.expr(e)? == Type::Bool { Ok(()) } else { Err(Diagnostic::new(e.span, "condition must be bool")) }
    }
    fn expr(&mut self, e: &Expr) -> Result<Type, Diagnostic> {
        use Instruction::*;
        let ty = match &e.kind {
            ExprKind::Literal(v) => { self.emit(Push(*v), e.span); v.ty() }
            ExprKind::Name(name) => { let (slot, ty) = self.lookup(name, e.span)?; self.emit(Load(slot), e.span); ty }
            ExprKind::Unary(op, inner) => {
                let t = self.expr(inner)?;
                if !((*op == Op::Neg && numeric(t)) || (*op == Op::Not && t == Type::Bool)) { return Err(Diagnostic::new(e.span, "invalid unary operand")); }
                self.emit(Unary(*op), e.span); t
            }
            ExprKind::Binary(op, a, b) if matches!(op, Op::And | Op::Or) => {
                self.condition(a)?; let false_branch = self.emit(JumpFalse(0), a.span);
                if *op == Op::And {
                    self.condition(b)?; let end = self.emit(Jump(0), e.span);
                    self.patch(false_branch); self.emit(Push(Value::Bool(false)), e.span); self.patch(end);
                } else {
                    self.emit(Push(Value::Bool(true)), e.span); let end = self.emit(Jump(0), e.span);
                    self.patch(false_branch); self.condition(b)?; self.patch(end);
                }
                Type::Bool
            }
            ExprKind::Binary(op, a, b) => {
                let l = self.expr(a)?; let r = self.expr(b)?;
                let both_num = numeric(l) && numeric(r);
                let t = match op {
                    Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem if both_num => if l == Type::Float || r == Type::Float { Type::Float } else { Type::Int },
                    Op::Eq | Op::Ne if both_num || l == r => Type::Bool,
                    Op::Lt | Op::Le | Op::Gt | Op::Ge if both_num => Type::Bool,
                    _ => return Err(Diagnostic::new(e.span, "incompatible binary operands")),
                };
                self.emit(Binary(*op), e.span); t
            }
        };
        Ok(ty)
    }
}
fn numeric(t: Type) -> bool { matches!(t, Type::Int | Type::Float) }
