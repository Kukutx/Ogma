use std::{collections::{HashMap,BTreeSet},sync::Arc};
use ogma_diagnostics::{Diagnostic, Span};
use ogma_syntax::parser::{Expr, ExprKind, Op, Pattern, Stmt, StmtKind, Type, Value};

pub use ogma_bytecode::{Body, Instruction, Located, Program, VerifyLimits};
// Matchable scalar keys have a total order. Float and array patterns are
// excluded by the language, so no partial-order or NaN semantics enter here.
#[derive(PartialEq,Eq,PartialOrd,Ord)]
enum MatchKey<'a>{Int(i64),Bool(bool),Char(char),String(&'a str)}
impl<'a> MatchKey<'a>{
    fn of(value:&'a Value)->Option<Self>{
        Some(match value{
            Value::Int(n)=>Self::Int(*n),Value::Bool(b)=>Self::Bool(*b),
            Value::Char(c)=>Self::Char(*c),Value::String(s)=>Self::String(s),
            _=>return None,
        })
    }
}
#[derive(Clone)]
enum Signature {
    Internal { id:usize,params:Arc<[Type]>,result:Type },
    External(Arc<ogma_bytecode::HostSignature>),
}
impl Signature{
    fn params(&self)->&[Type]{match self{Self::Internal{params,..}=>params,Self::External(sig)=>&sig.params}}
    fn result(&self)->Type{match self{Self::Internal{result,..}=>*result,Self::External(sig)=>sig.result}}
    fn instruction(&self)->Instruction{match self{
        Self::Internal{id,..}=>Instruction::Call(*id),
        Self::External(sig)=>Instruction::HostCall(Arc::clone(sig)),
    }}
}
mod ast;
pub use ast::AstBudget;
pub fn compile(stmts: &[Stmt]) -> Result<Program, Diagnostic> {
    compile_with_limits(stmts,VerifyLimits::default())
}
/// Apply instruction and local-slot ceilings during code generation rather
/// than building an oversized intermediate program and rejecting it later.
/// Stack depth remains checked by the final bytecode verifier.
pub fn compile_with_limits(stmts:&[Stmt],limits:VerifyLimits)->Result<Program,Diagnostic>{
    ast::validate(stmts)?;
    let mut signatures = HashMap::new();
    let mut declarations = Vec::new();
    for s in stmts {
        if let StmtKind::Function(name, params, result, _) = &s.kind {
            if declarations.len()>=4095{return Err(Diagnostic::new(s.span,"function body limit exceeded"));}
            if params.len()>limits.slots{return Err(Diagnostic::new(s.span,"local slot limit exceeded"));}
            let signature = Signature::Internal { id: declarations.len()+1, params: params.iter().map(|(_,t)|*t).collect::<Vec<_>>().into(), result:*result };
            if signatures.insert(name.clone(),signature).is_some() { return Err(Diagnostic::new(s.span,"duplicate function")); }
            declarations.push(s);
        } else if let StmtKind::External(name,params,result)=&s.kind {
            let mut names=std::collections::HashSet::new();
            if params.iter().any(|(n,_)|!names.insert(n)){return Err(Diagnostic::new(s.span,"duplicate parameter"));}
            let host=ogma_bytecode::HostSignature{name:name.clone(),params:params.iter().map(|(_,t)|*t).collect(),result:*result};
            if !host.valid(){return Err(Diagnostic::new(s.span,"invalid host signature"));}
            let signature=Signature::External(Arc::new(host));
            if signatures.insert(name.clone(),signature).is_some(){return Err(Diagnostic::new(s.span,"duplicate function"));}
        }
    }
    let mut remaining=limits.instructions;
    let mut data=DataBudget::default();
    let mut entry = Compiler::new(&signatures,None,remaining,limits.slots,&mut data);
    for stmt in stmts { if !matches!(stmt.kind,StmtKind::Function(..)|StmtKind::External(..)) { entry.stmt(stmt)?; } }
    let span = stmts.iter().rev().find(|s|!matches!(s.kind,StmtKind::Function(..)|StmtKind::External(..))).map_or(Span { start:0,end:0 },|s|s.span);
    entry.emit(Instruction::Halt,span)?;
    remaining-=entry.code.len();
    let mut bodies=vec![Body { name:"<entry>".into(),params:vec![],result:None,code:entry.code,slots:entry.slots }];
    for s in declarations {
        let StmtKind::Function(name,params,result,body)=&s.kind else { unreachable!() };
        let mut f=Compiler::new(&signatures,Some(*result),remaining,limits.slots,&mut data);
        for (name,ty) in params {
            if f.scopes[0].insert(name.clone(),(f.slots,*ty,false)).is_some() {return Err(Diagnostic::new(s.span,"duplicate parameter"));}
            f.slots+=1;
        }
        f.stmt(body)?;
        f.emit(Instruction::Trap,s.span)?;
        remaining-=f.code.len();
        bodies.push(Body { name:name.clone(),params:params.iter().map(|(_,t)|*t).collect(),result:Some(*result),code:f.code,slots:f.slots });
    }
    Program::module(bodies,limits)
}
struct Compiler<'a> { code: Vec<Located>, scopes: Vec<HashMap<String,(usize,Type,bool)>>, slots:usize, free_slots:[Vec<usize>;5*(ogma_syntax::parser::MAX_ARRAY_RANK as usize+1)], signatures:&'a HashMap<String,Signature>, result:Option<Type>, loops:Vec<LoopEdges>, instruction_limit:usize, slot_limit:usize, data:&'a mut DataBudget }
#[derive(Default)]
struct DataBudget{strings:usize,hosts:usize}
#[derive(Default)]
struct LoopEdges{breaks:Vec<usize>,continues:Vec<usize>}
impl<'a> Compiler<'a> {
    fn new(signatures:&'a HashMap<String,Signature>, result:Option<Type>,instruction_limit:usize,slot_limit:usize,data:&'a mut DataBudget)->Self {
        Self {code:vec![],scopes:vec![HashMap::new()],slots:0,free_slots:std::array::from_fn(|_|Vec::new()),signatures,result,loops:Vec::new(),instruction_limit,slot_limit,data}
    }
    // The verifier requires one static type per slot throughout a body.
    // Recycle only slots of that exact type, after lexical ownership ends.
    fn slot_class(ty:Type)->usize{
        use ogma_syntax::parser::Scalar;
        let (base,rank)=ty.base_rank();
        rank as usize*5+match base{Scalar::Int=>0,Scalar::Float=>1,Scalar::Bool=>2,Scalar::Char=>3,Scalar::String=>4}
    }
    fn allocate_slot(&mut self,ty:Type,span:Span)->Result<usize,Diagnostic>{
        if let Some(slot)=self.free_slots[Self::slot_class(ty)].pop(){return Ok(slot);}
        if self.slots>=self.slot_limit{return Err(Diagnostic::new(span,"local slot limit exceeded"));}
        let slot=self.slots;self.slots+=1;Ok(slot)
    }
    fn release_slot(&mut self,slot:usize,ty:Type){
        self.free_slots[Self::slot_class(ty)].push(slot);
    }
    fn close_scope(&mut self){
        let scope=self.scopes.pop().expect("compiler scope stack");
        let mut slots:Vec<_>=scope.into_values().map(|(slot,ty,_)|(slot,ty)).collect();
        // HashMap iteration order must not affect emitted bytecode.
        slots.sort_unstable_by_key(|(slot,_)|*slot);
        for (slot,ty) in slots.into_iter().rev(){self.release_slot(slot,ty);}
    }
    fn emit(&mut self, instruction: Instruction, span: Span) -> Result<usize,Diagnostic> {
        let i = self.code.len();
        if i>=self.instruction_limit{return Err(Diagnostic::new(span,"instruction count limit exceeded"));}
        match &instruction{
            Instruction::Push(Value::String(s))=>{
                self.data.strings=self.data.strings.checked_add(s.len())
                    .filter(|n|*n<=ogma_bytecode::MAX_MODULE_STRING_BYTES)
                    .ok_or_else(||Diagnostic::new(span,"string constant limit exceeded"))?;
            }
            Instruction::HostCall(sig)=>{
                self.data.hosts=self.data.hosts.checked_add(sig.name.len()+sig.params.len()+1)
                    .filter(|n|*n<=ogma_bytecode::MAX_MODULE_HOST_BYTES)
                    .ok_or_else(||Diagnostic::new(span,"host signature budget exceeded"))?;
            }
            _=>{}
        }
        self.code.push(Located { instruction, span }); Ok(i)
    }
    fn patch(&mut self, i: usize) {
        let target = self.code.len();
        self.code[i].instruction = match self.code[i].instruction.clone() {
            Instruction::Jump(_) => Instruction::Jump(target),
            Instruction::JumpFalse(_) => Instruction::JumpFalse(target),
            _ => unreachable!("internal compiler jump patch"),
        };
    }
    fn patch_to(&mut self,i:usize,target:usize){self.code[i].instruction=Instruction::Jump(target);}
    fn close_loop(&mut self,continue_target:usize){
        let edges=self.loops.pop().expect("compiler loop stack");
        let end=self.code.len();
        for i in edges.breaks{self.patch_to(i,end);}
        for i in edges.continues{self.patch_to(i,continue_target);}
    }
    fn lookup(&self, name: &str, span: Span) -> Result<(usize, Type,bool), Diagnostic> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied()).ok_or_else(|| Diagnostic::new(span, format!("undefined variable {name}")))
    }
    fn coerce(&mut self, from: Type, to: Type, span: Span) -> Result<(), Diagnostic> {
        if from == to { Ok(()) }
        else if from == Type::Int && to == Type::Float { self.emit(Instruction::Promote, span)?; Ok(()) }
        else { Err(Diagnostic::new(span, format!("cannot assign {from:?} to {to:?}"))) }
    }
    // Source control bodies are blocks, but the public AST also accepts
    // directly constructed single statements. They still own a lexical
    // scope; declarations must not leak into siblings or the outer body.
    fn scoped_stmt(&mut self,s:&Stmt)->Result<(),Diagnostic>{
        if matches!(s.kind,StmtKind::Block(_)){return self.stmt(s);}
        self.scopes.push(HashMap::new());
        let result=self.stmt(s);
        self.close_scope();
        result
    }
    fn stmt(&mut self, s: &Stmt) -> Result<(), Diagnostic> {
        use Instruction::*;
        match &s.kind {
            StmtKind::Import(..) => return Err(Diagnostic::new(s.span,"import requires module loader and module scope")),
            StmtKind::Function(..)|StmtKind::External(..) => return Err(Diagnostic::new(s.span,"functions must be declared at module scope")),
            StmtKind::Return(e) => {
                let target=self.result.ok_or_else(||Diagnostic::new(s.span,"return outside function"))?;
                let actual=self.expr(e)?; self.coerce(actual,target,e.span)?; self.emit(Return,s.span)?;
            }
            StmtKind::Declare(mutable,ty, name, init) => {
                if self.scopes.last().unwrap().contains_key(name) { return Err(Diagnostic::new(s.span, format!("duplicate variable {name}"))); }
                let actual = if let Some(e) = init { self.expr(e)? } else {
                    let ty = ty.ok_or_else(|| Diagnostic::new(s.span, "let requires an initializer"))?;
                    if let Some(element)=ty.array_element(){
                        self.emit(match element.scalar(){Some(s)=>MakeArray(s,0),None=>MakeNestedArray(element,0)},s.span)?;
                    }
                    else{
                        let v=match ty{Type::Int=>Value::Int(0),Type::Float=>Value::Float(0.0),Type::Bool=>Value::Bool(false),Type::Char=>Value::Char('\0'),Type::String=>Value::String("".into()),Type::Array(_)|Type::NestedArray(..)=>unreachable!()};
                        self.emit(Push(v),s.span)?;
                    }
                    ty
                };
                let target = ty.unwrap_or(actual);
                self.coerce(actual, target, s.span)?;
                let slot = self.allocate_slot(target,s.span)?;
                self.scopes.last_mut().unwrap().insert(name.clone(), (slot, target,*mutable));
                self.emit(Store(slot), s.span)?;
            }
            StmtKind::Assign(name, e) => {
                let (slot, ty,mutable) = self.lookup(name, s.span)?;
                if !mutable{return Err(Diagnostic::new(s.span,"cannot assign to immutable binding"));}
                let from = self.expr(e)?; self.coerce(from, ty, e.span)?; self.emit(Store(slot), s.span)?;
            }
            StmtKind::Print(e) => { self.expr(e)?; self.emit(Print, s.span)?; }
            StmtKind::Expr(e) => { self.expr(e)?; self.emit(Pop, s.span)?; }
            StmtKind::Block(stmts) => {
                self.scopes.push(HashMap::new());
                for stmt in stmts { self.stmt(stmt)?; }
                self.close_scope();
            }
            StmtKind::If(cond, yes, no) => {
                self.condition(cond)?;
                let jf = self.emit(JumpFalse(0), cond.span)?;
                self.scoped_stmt(yes)?;
                if let Some(no) = no {
                    let end = self.emit(Jump(0), s.span)?; self.patch(jf); self.scoped_stmt(no)?; self.patch(end);
                } else { self.patch(jf); }
            }
            StmtKind::While(cond, body) => {
                let start = self.code.len(); self.condition(cond)?;
                let end = self.emit(JumpFalse(0), cond.span)?; self.loops.push(LoopEdges::default()); self.scoped_stmt(body)?;
                self.emit(Jump(start), s.span)?; self.patch(end); self.close_loop(start);
            }
            StmtKind::Loop(body)=>{
                let start=self.code.len();self.loops.push(LoopEdges::default());self.scoped_stmt(body)?;
                self.emit(Jump(start),s.span)?;self.close_loop(start);
            }
            StmtKind::Break|StmtKind::Continue=>{
                if self.loops.is_empty(){return Err(Diagnostic::new(s.span,"loop control outside loop"));}
                let edge=self.emit(Jump(0),s.span)?;
                let current=self.loops.last_mut().unwrap();
                if matches!(s.kind,StmtKind::Break){current.breaks.push(edge);}else{current.continues.push(edge);}
            }
            StmtKind::For(name,low,high,body)=>{
                if self.expr(low)?!=Type::Int{return Err(Diagnostic::new(low.span,"range start must be int"));}
                let index=self.allocate_slot(Type::Int,low.span)?;self.emit(Store(index),low.span)?;
                if self.expr(high)?!=Type::Int{return Err(Diagnostic::new(high.span,"range end must be int"));}
                let limit=self.allocate_slot(Type::Int,high.span)?;self.emit(Store(limit),high.span)?;
                self.scopes.push(HashMap::new());
                self.scopes.last_mut().unwrap().insert(name.clone(),(index,Type::Int,false));
                let start=self.code.len();self.emit(Load(index),s.span)?;self.emit(Load(limit),s.span)?;self.emit(Binary(Op::Lt),s.span)?;
                let end=self.emit(JumpFalse(0),s.span)?;
                self.loops.push(LoopEdges::default());self.scoped_stmt(body)?;
                let increment=self.code.len();
                self.emit(Load(index),s.span)?;self.emit(Push(Value::Int(1)),s.span)?;self.emit(Binary(Op::Add),s.span)?;self.emit(Store(index),s.span)?;
                self.emit(Jump(start),s.span)?;self.patch(end);self.close_loop(increment);self.close_scope();
                self.release_slot(limit,Type::Int);
            }
        }
        Ok(())
    }
    // Generate a balanced dispatch tree for large integer matches. Every
    // leaf transfers control to exactly one arm or the common wildcard.
    // Arms themselves remain in source order for deterministic diagnostics.
    fn integer_dispatch(&mut self,slot:usize,keys:&[(i64,usize)],span:Span,edges:&mut Vec<(usize,usize)>,fallback:usize)->Result<(),Diagnostic>{
        use Instruction::*;
        if keys.len()==1{
            let (value,arm)=keys[0];
            self.emit(Load(slot),span)?;self.emit(Push(Value::Int(value)),span)?;
            self.emit(Binary(Op::Eq),span)?;
            let mismatch=self.emit(JumpFalse(0),span)?;
            edges.push((self.emit(Jump(0),span)?,arm));
            self.patch(mismatch);
            edges.push((self.emit(Jump(0),span)?,fallback));
            return Ok(());
        }
        let mid=keys.len()/2;
        self.emit(Load(slot),span)?;self.emit(Push(Value::Int(keys[mid].0)),span)?;
        self.emit(Binary(Op::Lt),span)?;
        let right=self.emit(JumpFalse(0),span)?;
        self.integer_dispatch(slot,&keys[..mid],span,edges,fallback)?;
        self.patch(right);
        self.integer_dispatch(slot,&keys[mid..],span,edges,fallback)
    }
    fn integer_match(&mut self,slot:usize,arms:&[(Pattern,Expr)],span:Span)->Result<Type,Diagnostic>{
        use Instruction::*;
        let fallback=arms.len()-1;
        let mut keys:Vec<_>=arms.iter().enumerate().filter_map(|(i,(pattern,_))|
            if let Pattern::Literal(Value::Int(n))=pattern{Some((*n,i))}else{None}).collect();
        keys.sort_unstable_by_key(|(n,_)|*n);
        let mut edges=Vec::new();
        self.integer_dispatch(slot,&keys,span,&mut edges,fallback)?;
        let mut starts=Vec::with_capacity(arms.len());
        let mut ends=Vec::new();let mut result=None;
        for (i,(_,arm)) in arms.iter().enumerate(){
            starts.push(self.code.len());
            let actual=self.expr(arm)?;
            if result.is_some_and(|t|t!=actual){return Err(Diagnostic::new(arm.span,"match arm types must agree"));}
            result=Some(actual);
            if i!=fallback{ends.push(self.emit(Jump(0),arm.span)?);}
        }
        for (edge,arm) in edges{self.patch_to(edge,starts[arm]);}
        for edge in ends{self.patch(edge);}
        self.release_slot(slot,Type::Int);
        result.ok_or_else(||Diagnostic::new(span,"empty match"))
    }
    fn condition(&mut self, e: &Expr) -> Result<(), Diagnostic> {
        if self.expr(e)? == Type::Bool { Ok(()) } else { Err(Diagnostic::new(e.span, "condition must be bool")) }
    }
    fn expr(&mut self, e: &Expr) -> Result<Type, Diagnostic> {
        use Instruction::*;
        let ty = match &e.kind {
            ExprKind::Literal(v) => { self.emit(Push(v.clone()), e.span)?; v.ty() }
            ExprKind::Name(name) => { let (slot, ty,_) = self.lookup(name, e.span)?; self.emit(Load(slot), e.span)?; ty }
            ExprKind::Match(subject,arms)=>{
                let ty=self.expr(subject)?;
                if !matches!(ty,Type::Int|Type::Bool|Type::Char|Type::String){
                    return Err(Diagnostic::new(subject.span,"match requires int, bool, char or string"));
                }
                let mut seen=BTreeSet::new();let mut complete=false;
                for (pattern,arm) in arms{
                    if complete{return Err(Diagnostic::new(arm.span,"unreachable match arm"));}
                    match pattern{
                        Pattern::Wildcard=>complete=true,
                        Pattern::Literal(value)=>{
                            if value.ty()!=ty{return Err(Diagnostic::new(arm.span,"match pattern type mismatch"));}
                            let key=MatchKey::of(value).ok_or_else(||Diagnostic::new(arm.span,"unsupported match pattern"))?;
                            if !seen.insert(key){return Err(Diagnostic::new(arm.span,"duplicate match pattern"));}
                            if ty==Type::Bool&&seen.len()==2{complete=true;}
                        }
                    }
                }
                if !complete{return Err(Diagnostic::new(e.span,"non-exhaustive match"));}
                let slot=self.allocate_slot(ty,subject.span)?;self.emit(Store(slot),subject.span)?;
                if ty==Type::Int&&seen.len()>=8{return self.integer_match(slot,arms,subject.span);}
                let mut result=None;let mut ends=Vec::new();
                for (i,(pattern,arm)) in arms.iter().enumerate(){
                    let last=i+1==arms.len();
                    let fail=if !last{
                        let Pattern::Literal(value)=pattern else{return Err(Diagnostic::new(arm.span,"unreachable match arm"));};
                        self.emit(Load(slot),subject.span)?;self.emit(Push(value.clone()),arm.span)?;
                        self.emit(Binary(Op::Eq),arm.span)?;Some(self.emit(JumpFalse(0),arm.span)?)
                    }else{None};
                    let actual=self.expr(arm)?;
                    if result.is_some_and(|t|t!=actual){return Err(Diagnostic::new(arm.span,"match arm types must agree"));}
                    result=Some(actual);
                    if let Some(fail)=fail{ends.push(self.emit(Jump(0),arm.span)?);self.patch(fail);}
                }
                for edge in ends{self.patch(edge);}
                self.release_slot(slot,ty);
                result.ok_or_else(||Diagnostic::new(e.span,"empty match"))?
            }
            ExprKind::Conditional(condition,yes,no)=>{
                self.condition(condition)?;
                let jf=self.emit(JumpFalse(0),condition.span)?;
                let a=self.expr(yes)?;
                let end=self.emit(Jump(0),yes.span)?;
                self.patch(jf);let b=self.expr(no)?;
                if a!=b{return Err(Diagnostic::new(e.span,"conditional branch types must match"));}
                self.patch(end);a
            }
            ExprKind::Array(values)=>{
                let mut element=None;
                for item in values{
                    let ty=self.expr(item)?;
                    if element.is_some_and(|s|s!=ty){return Err(Diagnostic::new(item.span,"array elements must have one type"));}
                    element=Some(ty);
                }
                let element=element.ok_or_else(||Diagnostic::new(e.span,"empty array literal"))?;
                let ty=Type::array_of(element).ok_or_else(||Diagnostic::new(e.span,"array nesting limit exceeded"))?;
                self.emit(match element.scalar(){Some(s)=>MakeArray(s,values.len()),None=>MakeNestedArray(element,values.len())},e.span)?;ty
            }
            ExprKind::Index(array,index)=>{
                let element=self.expr(array)?.array_element().ok_or_else(||Diagnostic::new(array.span,"index requires array"))?;
                if self.expr(index)?!=Type::Int{return Err(Diagnostic::new(index.span,"array index must be int"));}
                self.emit(Index,e.span)?;element
            }
            ExprKind::Length(array)=>{
                if self.expr(array)?.array_element().is_none(){return Err(Diagnostic::new(array.span,"len requires array"));}
                self.emit(Length,e.span)?;Type::Int
            }
            ExprKind::Call(name,args) => {
                let sig=self.signatures.get(name).cloned().ok_or_else(||Diagnostic::new(e.span,format!("unknown function {name}")))?;
                if args.len()!=sig.params().len() {return Err(Diagnostic::new(e.span,"incorrect argument count"));}
                for (arg,target) in args.iter().zip(sig.params().iter().copied()) {let actual=self.expr(arg)?; self.coerce(actual,target,arg.span)?;}
                self.emit(sig.instruction(),e.span)?; sig.result()
            }
            ExprKind::Unary(op, inner) => {
                let t = self.expr(inner)?;
                let result=ogma_bytecode::types::unary(*op,t).ok_or_else(||Diagnostic::new(e.span,"invalid unary operand"))?;
                self.emit(Unary(*op), e.span)?; result
            }
            ExprKind::Binary(op, a, b) if matches!(op, Op::And | Op::Or) => {
                self.condition(a)?; let false_branch = self.emit(JumpFalse(0), a.span)?;
                if *op == Op::And {
                    self.condition(b)?; let end = self.emit(Jump(0), e.span)?;
                    self.patch(false_branch); self.emit(Push(Value::Bool(false)), e.span)?; self.patch(end);
                } else {
                    self.emit(Push(Value::Bool(true)), e.span)?; let end = self.emit(Jump(0), e.span)?;
                    self.patch(false_branch); self.condition(b)?; self.patch(end);
                }
                Type::Bool
            }
            ExprKind::Binary(op, a, b) => {
                let l = self.expr(a)?; let r = self.expr(b)?;
                let t=ogma_bytecode::types::binary(*op,l,r).ok_or_else(||Diagnostic::new(e.span,"incompatible binary operands"))?;
                self.emit(Binary(*op), e.span)?; t
            }
        };
        Ok(ty)
    }
}


#[cfg(test)]
mod budget_tests{
    use super::*;
    fn ast(source:&str)->Vec<Stmt>{ogma_syntax::parser::parse(ogma_syntax::lexer::lex(source).unwrap()).unwrap()}
    #[test]fn generation_limits_are_shared_across_bodies_and_check_every_emit(){
        let tree=ast("fn f(n:int)->int = n+1; print(f(41));");
        let p=compile(&tree).unwrap();
        let exact=VerifyLimits{instructions:p.instruction_count(),slots:p.max_slots(),stack:p.max_stack()};
        assert!(compile_with_limits(&tree,exact).is_ok());
        assert!(compile_with_limits(&tree,VerifyLimits{instructions:exact.instructions-1,..exact}).unwrap_err().message.contains("instruction count"));
        assert!(compile_with_limits(&tree,VerifyLimits{slots:0,..exact}).unwrap_err().message.contains("local slot"));
        assert!(compile_with_limits(&tree,VerifyLimits{stack:0,..exact}).is_err());
        assert!(compile_with_limits(&[],VerifyLimits{instructions:0,..VerifyLimits::default()}).is_err());
    }
    #[test]fn constant_budgets_are_charged_at_emission_even_for_shared_values(){
        let span=Span{start:1,end:2};let signatures=HashMap::new();
        let mut data=DataBudget{strings:ogma_bytecode::MAX_MODULE_STRING_BYTES-1,hosts:ogma_bytecode::MAX_MODULE_HOST_BYTES-2};
        let sig=Arc::new(ogma_bytecode::HostSignature{name:"f".into(),params:vec![],result:Type::Int});
        {
            let mut c=Compiler::new(&signatures,None,10,0,&mut data);
            c.emit(Instruction::Push(Value::String("x".into())),span).unwrap();
            c.emit(Instruction::HostCall(sig.clone()),span).unwrap();
        }
        let mut c=Compiler::new(&signatures,Some(Type::Int),10,0,&mut data);
        assert!(c.emit(Instruction::Push(Value::String("x".into())),span).unwrap_err().message.contains("string constant"));
        assert!(c.emit(Instruction::HostCall(sig),span).unwrap_err().message.contains("host signature"));
        assert!(c.code.is_empty());
    }
    #[test]fn slot_limits_allow_typed_reuse_and_bound_compiler_temporaries(){
        let limits=VerifyLimits{slots:1,..VerifyLimits::default()};
        assert!(compile_with_limits(&ast("{let a=1;print(a);} {let b=2;print(b);}"),limits).is_ok());
        assert!(compile_with_limits(&ast("let a=1;let b=2;print(a+b);"),limits).unwrap_err().message.contains("local slot"));
        assert!(compile_with_limits(&ast("for i in 0..3 {print(i);}"),limits).unwrap_err().message.contains("local slot"));
        let tree=ast("print(match 0 {0=>0,1=>1,2=>2,3=>3,4=>4,5=>5,6=>6,7=>7,_=>8});");
        let p=compile(&tree).unwrap();
        for n in 0..p.instruction_count(){
            assert!(compile_with_limits(&tree,VerifyLimits{instructions:n,..VerifyLimits::default()}).is_err());
        }
    }
}
