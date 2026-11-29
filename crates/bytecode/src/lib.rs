use pyc_diagnostics::{Diagnostic, Span};
pub use pyc_syntax::parser::{Op, Value};
#[derive(Debug, Clone, Copy)]
pub enum Instruction { Push(Value), Load(usize), Store(usize), Promote, Unary(Op), Binary(Op), Jump(usize), JumpFalse(usize), Pop, Print, Halt }
#[derive(Debug, Clone)]
pub struct Located { pub instruction: Instruction, pub span: Span }
#[derive(Debug, Clone)]
pub struct Program { code: Vec<Located>, slots: usize, max_stack: usize }
#[derive(Debug, Clone, Copy)]
pub struct VerifyLimits { pub instructions: usize, pub slots: usize, pub stack: usize }
impl Default for VerifyLimits {
    fn default() -> Self { Self { instructions: 1_000_000, slots: 65_536, stack: 4096 } }
}
impl Program {
    pub fn new(code: Vec<Located>, slots: usize, limits: VerifyLimits) -> Result<Self, Diagnostic> {
        let span = Span { start: 0, end: 0 };
        if code.is_empty() || code.len() > limits.instructions || slots > limits.slots {
            return Err(Diagnostic::new(span, "bytecode size exceeds limit or is empty"));
        }
        // Validate even unreachable instructions; arbitrary callers may construct IR.
        for loc in &code {
            use Instruction::*;
            match loc.instruction {
                Load(i) | Store(i) if i >= slots => return Err(Diagnostic::new(loc.span, "invalid local slot")),
                Jump(i) | JumpFalse(i) if i >= code.len() => return Err(Diagnostic::new(loc.span, "invalid jump target")),
                Push(Value::Float(x)) if !x.is_finite() => return Err(Diagnostic::new(loc.span, "non-finite constant")),
                Unary(op) if !matches!(op, Op::Neg | Op::Not) => return Err(Diagnostic::new(loc.span, "invalid unary opcode")),
                Binary(op) if matches!(op, Op::Neg | Op::Not | Op::And | Op::Or) => return Err(Diagnostic::new(loc.span, "invalid binary opcode")),
                _ => {}
            }
        }
        let mut heights = vec![None; code.len()];
        let mut pending = vec![0];
        heights[0] = Some(0usize);
        let mut max_stack = 0;
        while let Some(pc) = pending.pop() {
            let loc = &code[pc];
            let h = heights[pc].unwrap();
            use Instruction::*;
            let (pop, push) = match loc.instruction {
                Push(_) | Load(_) => (0, 1),
                Store(_) | Pop | Print | JumpFalse(_) => (1, 0),
                Promote | Unary(_) => (1, 1),
                Binary(_) => (2, 1),
                Jump(_) | Halt => (0, 0),
            };
            let next_height = h.checked_sub(pop).and_then(|v| v.checked_add(push)).ok_or_else(|| Diagnostic::new(loc.span, "invalid stack effect"))?;
            if next_height > limits.stack { return Err(Diagnostic::new(loc.span, "stack limit exceeded")); }
            max_stack = max_stack.max(next_height);
            if matches!(loc.instruction, Halt) {
                if h != 0 { return Err(Diagnostic::new(loc.span, "nonempty stack at halt")); }
                continue;
            }
            let mut visit = |target: usize| -> Result<(), Diagnostic> {
                let slot = heights.get_mut(target).ok_or_else(|| Diagnostic::new(loc.span, "control flow falls off program"))?;
                match *slot {
                    Some(old) if old != next_height => Err(Diagnostic::new(loc.span, "inconsistent stack height at join")),
                    Some(_) => Ok(()),
                    None => { *slot = Some(next_height); pending.push(target); Ok(()) }
                }
            };
            match loc.instruction {
                Jump(t) => visit(t)?,
                JumpFalse(t) => { visit(t)?; visit(pc + 1)?; }
                _ => visit(pc + 1)?,
            }
        }
        Ok(Self { code, slots, max_stack })
    }
    pub fn instructions(&self) -> &[Located] { &self.code }
    pub fn slot_count(&self) -> usize { self.slots }
    pub fn max_stack(&self) -> usize { self.max_stack }
}

pub trait Backend {
    type Output;
    type Error;
    fn emit(&self, program: &Program) -> Result<Self::Output, Self::Error>;
}
pub struct TextBackend;
impl Backend for TextBackend {
    type Output = String;
    type Error = std::fmt::Error;
    fn emit(&self, program: &Program) -> Result<String, Self::Error> {
        use std::fmt::Write;
        let mut out = String::new();
        for (i, loc) in program.instructions().iter().enumerate() {
            writeln!(out, "{i:04} {:?} @ {}..{}", loc.instruction, loc.span.start, loc.span.end)?;
        }
        Ok(out)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn p(ops: &[Instruction]) -> Result<Program, Diagnostic> {
        Program::new(ops.iter().map(|instruction| Located { instruction: *instruction, span: Span { start: 0, end: 0 } }).collect(), 0, VerifyLimits::default())
    }
    #[test]
    fn rejects_invalid_control_flow_and_stack() {
        use Instruction::*;
        assert!(p(&[Jump(9)]).is_err());
        assert!(p(&[Pop, Halt]).is_err());
        assert!(p(&[Push(Value::Bool(true)), JumpFalse(3), Push(Value::Int(1)), Halt]).is_err());
        assert!(p(&[Load(0), Pop, Halt]).is_err());
        assert!(p(&[Push(Value::Int(1)), Halt]).is_err());
        assert!(p(&[Push(Value::Int(1)), Pop, Halt]).is_ok());
    }
}
