pub mod codec;
pub mod eval;
pub mod types;
pub mod cfg;
pub mod link;
mod verify;
use ogma_diagnostics::{Diagnostic, Span, source_map::SourceMap};
use std::sync::{Arc,OnceLock};
type DependencyCache=Arc<OnceLock<Box<[OnceLock<link::BodyDependencies>]>>>;
pub use ogma_syntax::parser::{Op, Value, Type, Scalar, Array, MAX_STRING_BYTES, MAX_ARRAY_ELEMENTS, MAX_ARRAY_RANK, MAX_LOGICAL_ARRAY_ELEMENTS};
/// Logical encoded constant budgets, shared by codegen and verification.
pub const MAX_MODULE_STRING_BYTES:usize=8*1024*1024;
pub const MAX_MODULE_HOST_BYTES:usize=8*1024*1024;
/// Shared frontend, linker and artifact metadata ceilings.
pub const MAX_BODY_NAME_BYTES:usize=4096;
pub const MAX_MODULE_BODIES:usize=4096;
pub const MAX_HOST_NAME_BYTES:usize=256;
#[derive(Debug, Clone)]
pub enum Instruction { Push(Value), Load(usize), Store(usize), Promote, Unary(Op), Binary(Op), Jump(usize), JumpFalse(usize), Pop, Print, Call(usize), Return, Trap, Halt, MakeArray(Scalar,usize), MakeNestedArray(Type,usize), Index, Length, HostCall(std::sync::Arc<HostSignature>) }
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct HostSignature{pub name:String,pub params:Vec<Type>,pub result:Type}
impl HostSignature{
    pub fn valid(&self)->bool{
        self.params.len()<=128&&Self::valid_name(&self.name)
    }
    /// Syntax and length shared by host signatures and explicit import bindings.
    pub fn valid_name(name:&str)->bool{
        !name.is_empty()&&name.len()<=MAX_HOST_NAME_BYTES&&name.split('.').all(|part|{
            let mut b=part.bytes();b.next().is_some_and(|c|c.is_ascii_alphabetic()||c==b'_')&&b.all(|c|c.is_ascii_alphanumeric()||c==b'_')
        })
    }
}
#[derive(Debug, Clone)]
pub struct Located { pub instruction: Instruction, pub span: Span }
#[derive(Debug, Clone)]
pub struct Body { pub name: String, pub params: Vec<Type>, pub result: Option<Type>, pub code: Vec<Located>, pub slots: usize }
#[derive(Debug, Clone)]
pub struct Program {
    bodies:std::sync::Arc<[Body]>,
    max_stack:usize,
    max_slots:usize,
    instructions:usize,
    source_map:Option<SourceMap>,
    dependencies:DependencyCache,
}
#[derive(Debug, Clone, Copy)]
pub struct VerifyLimits { pub instructions: usize, pub slots: usize, pub stack: usize }
impl Default for VerifyLimits {
    fn default() -> Self { Self { instructions: 1_000_000, slots: 65_536, stack: 4096 } }
}
impl Program {
    pub fn new(code: Vec<Located>, slots: usize, limits: VerifyLimits) -> Result<Self, Diagnostic> {
        Self::module(vec![Body { name: "<entry>".into(), params: vec![], result: None, code, slots }], limits)
    }
    pub fn module(bodies: Vec<Body>, limits: VerifyLimits) -> Result<Self, Diagnostic> {
        let mut work=verify::MAX_WORK;
        Self::module_with_remaining(bodies,limits,&mut work)
    }
    /// Validate a complete module using a caller-owned allowance. Metadata,
    /// structural scans and dataflow all consume the same bounded budget.
    /// No Program is returned on failure; admitted work is not refunded.
    pub fn module_with_remaining(bodies:Vec<Body>,limits:VerifyLimits,remaining:&mut usize)->Result<Self,Diagnostic>{
        let allowance=(*remaining).min(verify::MAX_WORK);
        let mut work=allowance;
        let result=Self::module_impl(bodies,limits,&mut work);
        *remaining-=allowance-work;
        result
    }
    fn module_impl(bodies:Vec<Body>,limits:VerifyLimits,work:&mut usize)->Result<Self,Diagnostic>{
        let span = Span { start: 0, end: 0 };
        if bodies.is_empty() || bodies.len() > MAX_MODULE_BODIES || bodies[0].result.is_some() || !bodies[0].params.is_empty() {
            return Err(Diagnostic::new(span, "invalid module entry"));
        }
        let mut total = 0usize;
        let mut string_bytes=0usize;
        let mut host_bytes=0usize;
        let mut host_names=std::collections::BTreeMap::new();
        let mut max_stack = 0;
        let mut max_slots = 0;
        let exhausted=||Diagnostic::new(span,"verification work limit exceeded");
        *work=work.checked_sub(bodies.len()).ok_or_else(exhausted)?;
        // Preflight the aggregate body metadata before any instruction scan.
        for (index, body) in bodies.iter().enumerate() {
            total = total.checked_add(body.code.len()).ok_or_else(|| Diagnostic::new(span, "instruction count overflow"))?;
            if total > limits.instructions || body.slots > limits.slots || body.params.len() > 128 || body.name.len()>MAX_BODY_NAME_BYTES || body.name.is_empty() || body.params.len() > body.slots || body.code.is_empty() || (index != 0 && body.result.is_none()) {
                return Err(Diagnostic::new(span, "invalid body or bytecode size limit"));
            }
            max_slots=max_slots.max(body.slots);
        }
        // Both metadata and structural scans are unavoidable for every
        // instruction, including unreachable code. Admit them together.
        *work=work.checked_sub(total.checked_mul(2).ok_or_else(exhausted)?).ok_or_else(exhausted)?;
        for body in &bodies{
            for loc in &body.code {
                if loc.span.start>loc.span.end || loc.span.end>u32::MAX as usize{return Err(Diagnostic::new(loc.span,"invalid source span"));}
                if let Instruction::HostCall(sig)=&loc.instruction{
                    if !sig.valid(){return Err(Diagnostic::new(loc.span,"invalid host signature"));}
                    *work=work.checked_sub(sig.name.len()+sig.params.len()+1).ok_or_else(exhausted)?;
                    host_bytes=host_bytes.checked_add(sig.name.len()+sig.params.len()+1).filter(|n|*n<=MAX_MODULE_HOST_BYTES).ok_or_else(||Diagnostic::new(loc.span,"host signature budget exceeded"))?;
                    if let Some(old)=host_names.insert(sig.name.as_str(),sig.as_ref()){
                        if old!=sig.as_ref(){return Err(Diagnostic::new(loc.span,"conflicting host signatures"));}
                    }
                }
                if let Instruction::Push(Value::String(s))=&loc.instruction {
                    string_bytes=string_bytes.checked_add(s.len()).ok_or_else(||Diagnostic::new(loc.span,"string constant size overflow"))?;
                    if s.len()>MAX_STRING_BYTES || string_bytes>MAX_MODULE_STRING_BYTES {return Err(Diagnostic::new(loc.span,"string constant limit exceeded"));}
                }
            }
        }
        // Check metadata for every callee before running any dataflow analysis.
        for body in &bodies{
            max_stack=max_stack.max(Self::verify_body(body,&bodies,limits,work)?);
        }
        Ok(Self { bodies:bodies.into(),max_stack,max_slots,instructions:total,source_map:None,dependencies:Arc::new(OnceLock::new()) })
    }
    fn verify_body(body: &Body, bodies: &[Body], limits: VerifyLimits, work:&mut usize) -> Result<usize, Diagnostic> {
        let code = &body.code;
        let slots = body.slots;
        // Validate even unreachable instructions; arbitrary callers may construct IR.
        for loc in code {
            use Instruction::*;
            match loc.instruction {
                Load(i) | Store(i) if i >= slots => return Err(Diagnostic::new(loc.span, "invalid local slot")),
                Jump(i) | JumpFalse(i) if i >= code.len() => return Err(Diagnostic::new(loc.span, "invalid jump target")),
                Call(i) if i == 0 || i >= bodies.len() => return Err(Diagnostic::new(loc.span, "invalid call target")),
                Return if body.result.is_none() => return Err(Diagnostic::new(loc.span, "return in entry body")),
                Halt if body.result.is_some() => return Err(Diagnostic::new(loc.span, "halt in function")),
                Push(Value::Array(_))=>return Err(Diagnostic::new(loc.span,"array constants must use MakeArray")),
                MakeArray(_,n)|MakeNestedArray(_,n) if n>MAX_ARRAY_ELEMENTS=>return Err(Diagnostic::new(loc.span,"array length limit exceeded")),
                MakeNestedArray(t,_) if t.array_element().is_none()||Type::array_of(t).is_none()=>return Err(Diagnostic::new(loc.span,"invalid nested array type")),
                Push(Value::Float(x)) if !x.is_finite() => return Err(Diagnostic::new(loc.span, "non-finite constant")),
                Unary(op) if !matches!(op, Op::Neg | Op::Not) => return Err(Diagnostic::new(loc.span, "invalid unary opcode")),
                Binary(op) if matches!(op, Op::Neg | Op::Not | Op::And | Op::Or) => return Err(Diagnostic::new(loc.span, "invalid binary opcode")),
                _ => {}
            }
        }
        verify::verify(body,bodies,limits,work).map(|(stack,_)|stack)
    }
    /// Recompute exact verified local types on demand, without retaining an
    /// extra type table in every loaded module. Unreachable-only or unused
    /// slots have no known type. This uses the same bounded verifier.
    pub fn local_types(&self,id:usize)->Result<Vec<Option<Type>>,Diagnostic>{
        let mut work=verify::MAX_WORK;
        self.local_types_with_budget(id,&mut work)
    }
    /// Recompute types using a caller-owned remaining work allowance.
    /// Successful work and work done before an analysis failure are charged.
    /// No partial type table is returned; the verifier's own ceiling remains.
    pub fn local_types_with_budget(&self,id:usize,work:&mut usize)->Result<Vec<Option<Type>>,Diagnostic>{
        let body=self.bodies.get(id).ok_or_else(||Diagnostic::new(Span{start:0,end:0},"invalid function body"))?;
        let limits=VerifyLimits{instructions:self.instructions,slots:self.max_slots,stack:self.max_stack};
        let allowance=(*work).min(verify::MAX_WORK);
        let mut remaining=allowance;
        let result=verify::verify(body,&self.bodies,limits,&mut remaining).map(|(_,types)|types);
        *work-=allowance-remaining;
        result
    }
    /// Recheck caller limits against the facts recorded by the verifier.
    /// Bodies are immutable; no dataflow analysis or code clone is needed.
    pub fn check_limits(&self,limits:VerifyLimits)->Result<(),Diagnostic>{
        let span=Span{start:0,end:0};
        if self.instructions>limits.instructions{return Err(Diagnostic::new(span,"instruction count limit exceeded"));}
        if self.max_slots>limits.slots{return Err(Diagnostic::new(span,"slot limit exceeded"));}
        if self.max_stack>limits.stack{return Err(Diagnostic::new(span,"stack limit exceeded"));}
        Ok(())
    }
    pub fn instruction_count(&self)->usize{self.instructions}
    pub fn max_slots(&self)->usize{self.max_slots}
    pub fn source_map(&self)->Option<&SourceMap>{self.source_map.as_ref()}
    /// Source metadata is optional but must cover every instruction span.
    pub fn with_source_map(self,map:SourceMap)->Result<Self,Diagnostic>{
        let mut work=verify::MAX_WORK;
        self.with_source_map_with_remaining(map,&mut work)
    }
    /// Admit the complete span validation scan before inspecting any spans.
    /// An already attached identical immutable map needs no further work.
    pub fn with_source_map_with_remaining(mut self,map:SourceMap,work:&mut usize)->Result<Self,Diagnostic>{
        if self.source_map.as_ref().is_some_and(|old|old.shares_storage(&map)){return Ok(self);}
        *work=work.checked_sub(self.instructions).ok_or_else(||Diagnostic::new(Span{start:0,end:0},"source map validation work limit exceeded"))?;
        for body in self.bodies.iter(){
            for loc in &body.code{
                if !map.covers(loc.span){return Err(Diagnostic::new(loc.span,"instruction span outside source map"));}
            }
        }
        self.source_map=Some(map);Ok(self)
    }
    pub fn instructions(&self) -> &[Located] { &self.bodies[0].code }
    pub fn slot_count(&self) -> usize { self.bodies[0].slots }
    pub fn bodies(&self) -> &[Body] { &self.bodies }
    // Cache only bodies reached by dependency analysis. Immutable Program
    // clones share this index; transformed programs receive a fresh index.
    pub(crate) fn body_dependencies(&self,id:usize)->&link::BodyDependencies{
        let entries=self.dependencies.get_or_init(||(0..self.bodies.len())
            .map(|_|OnceLock::new()).collect::<Vec<_>>().into_boxed_slice());
        entries[id].get_or_init(||link::BodyDependencies::build(&self.bodies[id]))
    }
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
        for (id, body) in program.bodies().iter().enumerate() {
            writeln!(out, "body {id}: {}", body.name)?;
            for (i, loc) in body.code.iter().enumerate() {
                writeln!(out, "{i:04} {:?} @ {}..{}", loc.instruction, loc.span.start, loc.span.end)?;
            }
        }
        Ok(out)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn p(ops: &[Instruction]) -> Result<Program, Diagnostic> {
        Program::new(ops.iter().map(|instruction| Located { instruction: instruction.clone(), span: Span { start: 0, end: 0 } }).collect(), 0, VerifyLimits::default())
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

#[cfg(test)]
mod typed_tests{
    use super::*;
    fn code(ops:Vec<Instruction>)->Vec<Located>{ops.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect()}
    fn p(ops:Vec<Instruction>,slots:usize)->Result<Program,Diagnostic>{Program::new(code(ops),slots,VerifyLimits::default())}
    #[test]fn rejects_bad_types_and_uninitialized_loads(){
        use Instruction::*;
        assert!(p(vec![Push(Value::Bool(true)),Promote,Pop,Halt],0).is_err());
        assert!(p(vec![Push(Value::Bool(true)),Push(Value::Int(1)),Binary(Op::Add),Pop,Halt],0).is_err());
        assert!(p(vec![Push(Value::Int(1)),JumpFalse(2),Halt],0).is_err());
        assert!(p(vec![Load(0),Pop,Halt],1).is_err());
        assert!(p(vec![Push(Value::Bool(true)),JumpFalse(4),Push(Value::Int(1)),Store(0),Load(0),Pop,Halt],1).is_err());
        assert!(p(vec![Push(Value::Bool(true)),JumpFalse(4),Push(Value::Int(1)),Jump(5),Push(Value::Bool(false)),Pop,Halt],0).is_err());
    }
    #[test]fn verifies_loop_fixed_point_and_calls(){
        use Instruction::*;
        let valid=vec![Push(Value::Int(1)),Store(0),Load(0),Pop,Push(Value::Bool(false)),JumpFalse(7),Jump(2),Halt];
        assert!(p(valid,1).is_ok());
        let entry=Body{name:"entry".into(),params:vec![],result:None,slots:0,code:code(vec![Push(Value::Bool(true)),Call(1),Pop,Halt])};
        let callee=Body{name:"callee".into(),params:vec![Type::Int],result:Some(Type::Int),slots:1,code:code(vec![Load(0),Return])};
        assert!(Program::module(vec![entry,callee.clone()],VerifyLimits::default()).is_err());
        let entry=Body{name:"entry".into(),params:vec![],result:None,slots:0,code:code(vec![Push(Value::Int(1)),Call(1),Pop,Halt])};
        let bad=Body{code:code(vec![Push(Value::Bool(true)),Return]),..callee};
        assert!(Program::module(vec![entry,bad],VerifyLimits::default()).is_err());
    }
    #[test]fn shared_verified_program_rechecks_exact_resource_bounds(){
        use Instruction::*;
        let program=p(vec![Push(Value::Int(1)),Store(1),Load(1),Pop,Halt],2).unwrap();
        let clone=program.clone();
        assert!(std::ptr::eq(program.bodies(),clone.bodies()));
        assert_eq!((program.instruction_count(),program.max_slots(),program.max_stack()),(5,2,1));
        assert!(program.check_limits(VerifyLimits{instructions:5,slots:2,stack:1}).is_ok());
        assert!(program.check_limits(VerifyLimits{instructions:4,slots:2,stack:1}).is_err());
        assert!(program.check_limits(VerifyLimits{instructions:5,slots:1,stack:1}).is_err());
        assert!(program.check_limits(VerifyLimits{instructions:5,slots:2,stack:0}).is_err());
        assert!(Program::module(program.bodies().to_vec(),VerifyLimits{instructions:5,slots:2,stack:1}).is_ok());
    }
    #[test]fn compact_initialization_state_and_bounded_analysis(){
        use Instruction::*;
        let chain=|blocks:usize|{
            let mut ops:Vec<_>=(0..blocks).map(|i|Jump(i+1)).collect();
            ops.push(Halt);ops
        };
        // This valid program used to exhaust the per-block type-vector budget.
        assert!(p(chain(140),65_536).is_ok());
        assert!(p(chain(2200),65_536).unwrap_err().message.contains("analysis memory"));
    }
    #[test]fn definite_initialization_across_word_boundaries(){
        use Instruction::*;
        let joined=|right:Instruction|vec![
            Push(Value::Bool(true)),JumpFalse(5),
            Push(Value::Int(1)),Store(64),Jump(7),
            Push(Value::Int(2)),right,Load(64),Pop,Halt
        ];
        assert!(p(joined(Store(64)),65).is_ok());
        // Other path initialized a different bit in the preceding word.
        assert!(p(joined(Store(63)),65).unwrap_err().message.contains("not definitely initialized"));
        let bad=vec![Push(Value::Bool(true)),JumpFalse(5),
            Push(Value::Int(1)),Store(64),Jump(7),
            Push(Value::Bool(false)),Store(64),Halt];
        assert!(p(bad,65).unwrap_err().message.contains("local type changed"));
    }
}

#[cfg(test)]
mod local_type_budget_tests{
    use super::*;
    #[test]fn map_attachment_charges_coverage_and_reuses_identical_backing(){
        let p=Program::new(vec![Located{instruction:Instruction::Halt,span:Span{start:0,end:1}}],0,VerifyLimits::default()).unwrap();
        let mut map=SourceMap::default();map.add("main","x").unwrap();
        let mut none=0;
        assert!(p.clone().with_source_map_with_remaining(map.clone(),&mut none).is_err());
        assert_eq!(none,0);
        let mut exact=1;
        let mapped=p.clone().with_source_map_with_remaining(map.clone(),&mut exact).unwrap();
        assert_eq!(exact,0);
        assert!(mapped.clone().with_source_map_with_remaining(map,&mut exact).is_ok());
        let mut invalid=SourceMap::default();invalid.add("empty","").unwrap();
        let mut exact=1;
        assert!(mapped.with_source_map_with_remaining(invalid,&mut exact).unwrap_err().message.contains("outside source map"));
        assert_eq!(exact,0);
        assert!(p.source_map().is_none());
    }
    #[test]fn full_verification_shares_metadata_structural_and_dataflow_budget(){
        use Instruction::*;
        let span=Span{start:0,end:0};
        let body=Body{name:"entry".into(),params:vec![],result:None,slots:0,code:
            vec![Halt,Push(Value::Int(7)),Pop,Halt].into_iter().map(|instruction|Located{instruction,span}).collect()};
        let limits=VerifyLimits::default();
        let mut remaining=1000;
        let p=Program::module_with_remaining(vec![body.clone()],limits,&mut remaining).unwrap();
        let cost=1000-remaining;assert!(cost>9);
        let mut exact=cost*2;
        for _ in 0..2{
            assert_eq!(Program::module_with_remaining(vec![body.clone()],limits,&mut exact).unwrap().instruction_count(),p.instruction_count());
        }
        assert_eq!(exact,0);
        let mut short=cost-1;
        assert!(Program::module_with_remaining(vec![body.clone()],limits,&mut short).is_err());
        let mut below_scan=8;
        let mut invalid=body;
        invalid.code[1].instruction=Jump(999);
        assert!(Program::module_with_remaining(vec![invalid.clone()],limits,&mut below_scan).unwrap_err().message.contains("verification work"));
        let mut enough=1000;
        assert!(Program::module_with_remaining(vec![invalid],limits,&mut enough).unwrap_err().message.contains("invalid jump"));
    }
    #[test]fn type_queries_charge_the_callers_shared_budget(){
        use Instruction::*;
        let span=Span{start:0,end:0};
        let p=Program::new(vec![Push(Value::Int(7)),Store(0),Load(0),Print,Halt]
            .into_iter().map(|instruction|Located{instruction,span}).collect(),1,VerifyLimits::default()).unwrap();
        let mut empty=0;
        assert!(p.local_types_with_budget(0,&mut empty).is_err());
        let mut work=1024;
        assert_eq!(p.local_types_with_budget(0,&mut work).unwrap(),vec![Some(Type::Int)]);
        let cost=1024-work;assert!(cost>5);
        let mut exact=cost;assert!(p.local_types_with_budget(0,&mut exact).is_ok());assert_eq!(exact,0);
        let mut short=cost-1;assert!(p.local_types_with_budget(0,&mut short).is_err());assert!(short<cost-1);
        let mut shared=cost*2;assert!(p.local_types_with_budget(0,&mut shared).is_ok());
        assert!(p.local_types_with_budget(0,&mut shared).is_ok());assert_eq!(shared,0);
        assert!(p.local_types_with_budget(0,&mut shared).is_err());
    }
}
