//! Bounded forward dataflow over basic blocks. Local initialization is a must
//! property (intersection at joins); operand stacks must agree exactly.
use crate::{types,Body,Instruction,Type,VerifyLimits,Diagnostic};
// Conservative 16 MiB budget for retained state payloads, charging
// each operand type and static slot type as a full 64-bit word.
const MAX_STATE_WORDS:usize=2*1024*1024;
pub(crate) const MAX_WORK:usize=64*1024*1024;
#[derive(Clone,PartialEq,Eq)]
struct State{initialized:Vec<u64>,stack:Vec<Type>}
impl State{
    fn contains(&self,index:usize)->bool{
        self.initialized[index/64]&(1u64<<(index%64))!=0
    }
    fn insert(&mut self,index:usize){
        self.initialized[index/64]|=1u64<<(index%64);
    }
    fn words(&self)->usize{self.initialized.len()+self.stack.len()}
}
fn charge(work:&mut usize,n:usize,loc:&crate::Located)->Result<(),Diagnostic>{
    *work=work.checked_sub(n).ok_or_else(||Diagnostic::new(loc.span,"type analysis work limit exceeded"))?;
    Ok(())
}
fn filled<T:Clone>(len:usize,value:T,loc:&crate::Located)->Result<Vec<T>,Diagnostic>{
    let mut buffer=Vec::new();
    buffer.try_reserve_exact(len).map_err(|_|Diagnostic::new(loc.span,"type analysis storage capacity exceeded"))?;
    buffer.resize(len,value);Ok(buffer)
}
pub(crate) fn verify(body:&Body,bodies:&[Body],limits:VerifyLimits,work:&mut usize)->Result<(usize,Vec<Option<Type>>),Diagnostic>{
    use Instruction::*;
    let code=&body.code;
    let words=body.slots.div_ceil(64);
    let mut retained=body.slots.checked_add(words).filter(|n|*n<=MAX_STATE_WORDS)
        .ok_or_else(||Diagnostic::new(code[0].span,"type analysis memory limit exceeded"))?;
    // Account for structural graph construction even for mostly dead code,
    // before allocating its PC/block indices. State payloads are charged
    // separately below, including zero-slot and zero-stack bodies.
    charge(work,retained,&code[0])?;
    let graph=crate::cfg::Graph::build_with_remaining(code,work)?;
    let blocks=graph.blocks();
    // Graph storage and dataflow state indices are independent. Admit
    // both dense tables and parameter initialization before allocating.
    let index_work=blocks.len().checked_mul(2).and_then(|n|n.checked_add(body.params.len()))
        .ok_or_else(||Diagnostic::new(code[0].span,"type analysis work limit exceeded"))?;
    charge(work,index_work,&code[0])?;
    let mut states:Vec<Option<State>>=filled(blocks.len(),None,&code[0])?;
    let mut queued=filled(blocks.len(),false,&code[0])?;
    let mut initial=State{initialized:filled(words,0,&code[0])?,stack:Vec::new()};
    // Static slot types need only one table per body. Initialization is
    // a separate must-property; joins intersect bits, not type vectors.
    let mut slot_types=filled(body.slots,None,&code[0])?;
    for (i,ty) in body.params.iter().enumerate(){initial.insert(i);slot_types[i]=Some(*ty);}
    states[0]=Some(initial);
    let mut pending=filled(1,0usize,&code[0])?;queued[0]=true;
    let mut max_stack=0;
    while let Some(id)=pending.pop(){
        queued[id]=false;
        let start=blocks[id].start;let end=blocks[id].end;
        let saved=states[id].as_ref().expect("queued block has state");
        charge(work,saved.words()+1,&code[start])?;
        let mut state=saved.clone();
        let successors=blocks[id].successors;
        for loc in &code[start..end]{
            charge(work,1,loc)?;
            let err=|s:&str|Diagnostic::new(loc.span,s);
            let pop=|s:&mut State|s.stack.pop().ok_or_else(||err("invalid stack effect"));
            match &loc.instruction{
                Push(v)=>state.stack.push(v.ty()),
                Load(i)=>{
                    if !state.contains(*i){return Err(err("local not definitely initialized"));}
                    state.stack.push(slot_types[*i].ok_or_else(||err("local type missing"))?);
                }
                Store(i)=>{
                    let ty=pop(&mut state)?;
                    if slot_types[*i].is_some_and(|old|old!=ty){return Err(err("local type changed"));}
                    slot_types[*i]=Some(ty);state.insert(*i);
                }
                Promote=>{
                    if pop(&mut state)?!=Type::Int{return Err(err("invalid promotion type"));}
                    state.stack.push(Type::Float);
                }
                Unary(op)=>{let t=pop(&mut state)?;state.stack.push(types::unary(*op,t).ok_or_else(||err("invalid unary operand type"))?);}
                Binary(op)=>{let b=pop(&mut state)?;let a=pop(&mut state)?;state.stack.push(types::binary(*op,a,b).ok_or_else(||err("invalid binary operand types"))?);}
                MakeArray(element,n)=>{
                    charge(work,*n,loc)?;
                    for _ in 0..*n{if pop(&mut state)?!=element.ty(){return Err(err("array element type mismatch"));}}
                    state.stack.push(Type::Array(*element));
                }
                MakeNestedArray(element,n)=>{
                    charge(work,*n,loc)?;
                    for _ in 0..*n{if pop(&mut state)?!=*element{return Err(err("array element type mismatch"));}}
                    state.stack.push(Type::array_of(*element).ok_or_else(||err("invalid nested array type"))?);
                }
                Index=>{
                    if pop(&mut state)?!=Type::Int{return Err(err("array index must be int"));}
                    let element=pop(&mut state)?.array_element().ok_or_else(||err("index requires array"))?;
                    state.stack.push(element);
                }
                Length=>{
                    if pop(&mut state)?.array_element().is_none(){return Err(err("len requires array"));}
                    state.stack.push(Type::Int);
                }
                Jump(_)=>{break;}
                JumpFalse(_)=>{
                    if pop(&mut state)?!=Type::Bool{return Err(err("branch condition must be bool"));}
                    break;
                }
                Pop|Print=>{pop(&mut state)?;}
                HostCall(sig)=>{
                    charge(work,sig.params.len(),loc)?;
                    for ty in sig.params.iter().rev(){
                        if pop(&mut state)?!=*ty{return Err(err("host argument type mismatch"));}
                    }
                    state.stack.push(sig.result);
                }
                Call(i)=>{
                    let callee=&bodies[*i];
                    charge(work,callee.params.len(),loc)?;
                    for ty in callee.params.iter().rev(){
                        if pop(&mut state)?!=*ty{return Err(err("call argument type mismatch"));}
                    }
                    state.stack.push(callee.result.ok_or_else(||err("call target has no return type"))?);
                }
                Return=>{
                    if Some(pop(&mut state)?)!=body.result{return Err(err("return type mismatch"));}
                    if !state.stack.is_empty(){return Err(err("nonempty stack at termination"));}
                    break;
                }
                Halt=>{
                    if !state.stack.is_empty(){return Err(err("nonempty stack at termination"));}
                    break;
                }
                Trap=>return Err(err("reachable missing return")),
            }
            if state.stack.len()>limits.stack{return Err(err("stack limit exceeded"));}
            max_stack=max_stack.max(state.stack.len());

        }
        let loc=&code[end-1];
        for target in successors.into_iter().flatten(){
            if target>=code.len(){return Err(Diagnostic::new(loc.span,"control flow falls off program"));}
            let next=graph.block_at(target).ok_or_else(||Diagnostic::new(loc.span,"invalid successor"))?;
            charge(work,state.words()+1,loc)?;
            let changed=if let Some(old)=&mut states[next]{
                if old.stack!=state.stack{return Err(Diagnostic::new(loc.span,"inconsistent operand stack types at join"));}
                let mut changed=false;
                for (a,b) in old.initialized.iter_mut().zip(&state.initialized){
                    let intersection=*a&*b;
                    changed|=intersection!=*a;*a=intersection;
                }
                changed
            }else{
                retained=retained.checked_add(state.words()).filter(|n|*n<=MAX_STATE_WORDS)
                    .ok_or_else(||Diagnostic::new(loc.span,"type analysis memory limit exceeded"))?;
                states[next]=Some(state.clone());true
            };
            if changed&&!queued[next]{
                pending.try_reserve(1).map_err(|_|Diagnostic::new(loc.span,"type analysis worklist capacity exceeded"))?;
                queued[next]=true;pending.push(next);
            }
        }
    }
    Ok((max_stack,slot_types))
}

#[cfg(test)]
mod admission_tests{
    use super::*;
    use crate::{Located,Span};
    #[test]fn block_state_indices_are_admitted_before_allocation(){
        let span=Span{start:0,end:0};
        let count=257;
        let body=Body{name:"entry".into(),params:vec![],result:None,slots:0,
            code:vec![Located{instruction:Instruction::Halt,span};count]};
        let limits=VerifyLimits::default();
        // One PC index and block record per instruction. Unreachable
        // blocks still require a state slot and a queued bit each.
        let mut short=4*count-1;
        let e=verify(&body,core::slice::from_ref(&body),limits,&mut short).unwrap_err();
        assert!(e.message.contains("type analysis work"));
        assert_eq!(short,2*count-1);
        let mut exact=4*count+2;
        assert_eq!(verify(&body,core::slice::from_ref(&body),limits,&mut exact),Ok((0,vec![])));
        assert_eq!(exact,0);
    }
    #[test]fn dense_analysis_storage_rejects_unrepresentable_capacity(){
        let loc=Located{instruction:Instruction::Halt,span:Span{start:0,end:0}};
        assert!(filled(usize::MAX,0u64,&loc).is_err());
        assert_eq!(filled(3,0u64,&loc).unwrap(),vec![0;3]);
    }
}
