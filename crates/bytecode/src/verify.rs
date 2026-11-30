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
pub(crate) fn verify(body:&Body,bodies:&[Body],limits:VerifyLimits,work:&mut usize)->Result<(usize,Vec<Option<Type>>),Diagnostic>{
    use Instruction::*;
    let code=&body.code;
    let words=body.slots.div_ceil(64);
    let mut retained=body.slots.checked_add(words).filter(|n|*n<=MAX_STATE_WORDS)
        .ok_or_else(||Diagnostic::new(code[0].span,"type analysis memory limit exceeded"))?;
    // Account for structural graph construction even for mostly dead code,
    // before allocating its PC/block indices. State payloads are charged
    // separately below, including zero-slot and zero-stack bodies.
    charge(work,code.len(),&code[0])?;
    charge(work,retained,&code[0])?;
    let graph=crate::cfg::Graph::build(code)?;
    let blocks=graph.blocks();
    charge(work,blocks.len(),&code[0])?;
    let mut states:Vec<Option<State>>=vec![None;blocks.len()];
    let mut queued=vec![false;blocks.len()];
    let mut initial=State{initialized:vec![0;words],stack:Vec::new()};
    // Static slot types need only one table per body. Initialization is
    // a separate must-property; joins intersect bits, not type vectors.
    let mut slot_types=vec![None;body.slots];
    for (i,ty) in body.params.iter().enumerate(){initial.insert(i);slot_types[i]=Some(*ty);}
    states[0]=Some(initial);
    let mut pending=vec![0usize];queued[0]=true;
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
            if changed&&!queued[next]{queued[next]=true;pending.push(next);}
        }
    }
    Ok((max_stack,slot_types))
}
