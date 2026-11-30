//! Bounded must-constant analysis on verified basic blocks. A constant is
//! propagated only if every reachable predecessor agrees bit-for-bit.
use crate::{Pass,verify_like};
use ogma_bytecode::{cfg::Graph,eval,Body,Instruction,Program,Value,VerifyLimits};
use ogma_diagnostics::Diagnostic;

const MAX_CELLS:usize=512*1024;
pub(crate) const MAX_WORK:usize=8*1024*1024;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Constant{Int(i64),Float(u64),Bool(bool),Char(char)}
impl Constant{
    pub(crate) fn of(value:&Value)->Option<Self>{
        Some(match value{
            Value::Int(n)=>Self::Int(*n),Value::Float(n)=>Self::Float(n.to_bits()),
            Value::Bool(n)=>Self::Bool(*n),Value::Char(n)=>Self::Char(*n),
            _=>return None,
        })
    }
    pub(crate) fn value(self)->Value{
        match self{Self::Int(n)=>Value::Int(n),Self::Float(n)=>Value::Float(f64::from_bits(n)),
            Self::Bool(n)=>Value::Bool(n),Self::Char(n)=>Value::Char(n)}
    }
}
type Cell=Option<Constant>;
#[derive(Clone)]
struct State{locals:Vec<Cell>,stack:Vec<Cell>}
impl State{
    fn cells(&self)->usize{self.locals.len()+self.stack.len()}
    fn pop(&mut self)->Option<Cell>{self.stack.pop()}
    fn consume(&mut self,n:usize)->Option<()>{
        self.stack.truncate(self.stack.len().checked_sub(n)?);Some(())
    }
    fn join(&mut self,other:&Self)->Option<bool>{
        if self.stack.len()!=other.stack.len(){return None;}
        let mut changed=false;
        for (old,new) in self.locals.iter_mut().chain(&mut self.stack).zip(other.locals.iter().chain(&other.stack)){
            if old.is_some()&&old!=new{*old=None;changed=true;}
        }
        Some(changed)
    }
}
fn charge(work:&mut usize,n:usize)->Option<()>{*work=work.checked_sub(n)?;Some(())}
/// The input is verified. Unknown values remain unknown; failed evaluation
/// is never folded away. Calls cannot modify the current frame's locals.
fn transfer(state:&mut State,instruction:&Instruction,bodies:&[Body],work:&mut usize)->Option<()>{
    use Instruction::*;
    charge(work,1)?;
    match instruction{
        Push(v)=>state.stack.push(Constant::of(v)),
        Load(i)=>state.stack.push(state.locals[*i]),
        Store(i)=>{let value=state.pop()?;state.locals[*i]=value;}
        Promote=>{
            let value=state.pop()?.and_then(|v|eval::promote(v.value()).ok()).and_then(|v|Constant::of(&v));
            state.stack.push(value);
        }
        Unary(op)=>{
            let value=state.pop()?.and_then(|v|eval::unary(*op,v.value()).ok()).and_then(|v|Constant::of(&v));
            state.stack.push(value);
        }
        Binary(op)=>{
            let b=state.pop()?;let a=state.pop()?;
            let value=a.zip(b).and_then(|(a,b)|eval::binary(*op,a.value(),b.value()).ok()).and_then(|v|Constant::of(&v));
            state.stack.push(value);
        }
        MakeArray(_,n)|MakeNestedArray(_,n)=>{state.consume(*n)?;state.stack.push(None);}
        Index=>{state.consume(2)?;state.stack.push(None);}
        Length=>{state.pop()?;state.stack.push(None);}
        JumpFalse(_)|Pop|Print|Return=>{state.pop()?;}
        Call(id)=>{state.consume(bodies[*id].params.len())?;state.stack.push(None);}
        HostCall(sig)=>{state.consume(sig.params.len())?;state.stack.push(None);}
        Jump(_)|Trap|Halt=>{}
    }
    Some(())
}
/// Compute final entry states before rewriting any instruction. A work or
/// memory limit produces a conservative no-op, not an incomplete rewrite.
fn analyze(body:&Body,bodies:&[Body],graph:&Graph,work:&mut usize)->Option<Vec<Option<State>>>{
    let blocks=graph.blocks();
    if blocks.len()>MAX_CELLS||body.slots>MAX_CELLS{return None;}
    charge(work,blocks.len().checked_add(body.slots)?)?;
    let mut states=vec![None;blocks.len()];
    let mut retained=body.slots;
    states[0]=Some(State{locals:vec![None;body.slots],stack:Vec::new()});
    let mut pending=vec![0usize];let mut queued=vec![false;blocks.len()];queued[0]=true;
    while let Some(id)=pending.pop(){
        queued[id]=false;
        let saved=states[id].as_ref()?;
        charge(work,saved.cells())?;
        let mut state=saved.clone();
        let block=&blocks[id];
        for loc in &body.code[block.start..block.end]{
            transfer(&mut state,&loc.instruction,bodies,work)?;
            if state.cells()>MAX_CELLS{return None;}
        }
        for pc in block.successors.into_iter().flatten(){
            let next=graph.block_at(pc)?;
            charge(work,state.cells().checked_add(1)?)?;
            let changed=if let Some(old)=&mut states[next]{old.join(&state)?}
            else{
                retained=retained.checked_add(state.cells())?;
                if retained>MAX_CELLS{return None;}
                states[next]=Some(state.clone());true
            };
            if changed&&!queued[next]{queued[next]=true;pending.push(next);}
        }
    }
    Some(states)
}
pub(crate) fn replacements(body:&Body,bodies:&[Body],work:&mut usize)->Option<Vec<(usize,Constant)>>{
    if body.slots==0||!body.code.iter().any(|loc|matches!(loc.instruction,Instruction::Load(_))){return Some(Vec::new());}
    charge(work,body.code.len())?;
    let graph=Graph::build(&body.code).ok()?;
    let states=analyze(body,bodies,&graph,work)?;
    let mut changes=Vec::new();
    for (id,block) in graph.blocks().iter().enumerate(){
        let Some(mut state)=states[id].clone()else{continue;};
        charge(work,state.cells())?;
        for pc in block.start..block.end{
            let loc=&body.code[pc];
            if let Instruction::Load(i)=loc.instruction{
                if let Some(value)=state.locals[i]{changes.push((pc,value));}
            }
            transfer(&mut state,&loc.instruction,bodies,work)?;
        }
    }
    Some(changes)
}
#[derive(Default)]
pub struct ConstantPropagation;
impl Pass for ConstantPropagation{
    fn name(&self)->&str{"constant-propagation"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let mut work=MAX_WORK;
        let changes:Vec<_>=program.bodies().iter().map(|body|replacements(body,program.bodies(),&mut work).unwrap_or_default()).collect();
        if changes.iter().all(Vec::is_empty){program.check_limits(limits)?;return Ok(program.clone());}
        let mut bodies=program.bodies().to_vec();
        for (body,changes) in bodies.iter_mut().zip(changes){
            for (pc,value) in changes{body.code[pc].instruction=Instruction::Push(value.value());}
        }
        verify_like(bodies,limits,program)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::Instruction::*;
    use ogma_bytecode::Located;
    use ogma_diagnostics::Span;
    #[test]fn propagation_budget_fails_closed_without_rewriting(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let p=Program::new(vec![loc(Push(Value::Int(7))),loc(Store(0)),loc(Load(0)),loc(Print),loc(Halt)],1,VerifyLimits::default()).unwrap();
        assert!(replacements(&p.bodies()[0],p.bodies(),&mut 0).is_none());
        let mut work=MAX_WORK;
        let changes=replacements(&p.bodies()[0],p.bodies(),&mut work).unwrap();
        assert_eq!(changes,vec![(2,Constant::Int(7))]);
    }
    #[test]fn signed_zero_is_not_merged_as_an_equal_constant(){
        let mut a=State{locals:vec![Some(Constant::Float(0.0f64.to_bits()))],stack:vec![]};
        let b=State{locals:vec![Some(Constant::Float((-0.0f64).to_bits()))],stack:vec![]};
        assert_eq!(a.join(&b),Some(true));assert_eq!(a.locals,[None]);
    }
}
