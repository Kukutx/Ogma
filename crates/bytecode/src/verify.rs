//! Bounded forward dataflow over basic blocks. Local initialization is a must
//! property (intersection at joins); operand stacks must agree exactly.
use crate::{types,Body,Instruction,Type,VerifyLimits,Diagnostic};
const MAX_STATE_CELLS:usize=8*1024*1024;
pub(crate) const MAX_WORK:usize=64*1024*1024;
#[derive(Clone,PartialEq,Eq)]
struct State{locals:Vec<Option<Type>>,stack:Vec<Type>}
fn charge(work:&mut usize,n:usize,loc:&crate::Located)->Result<(),Diagnostic>{
    *work=work.checked_sub(n).ok_or_else(||Diagnostic::new(loc.span,"type analysis work limit exceeded"))?;
    Ok(())
}
pub(crate) fn verify(body:&Body,bodies:&[Body],limits:VerifyLimits,work:&mut usize)->Result<usize,Diagnostic>{
    use Instruction::*;
    let code=&body.code;
    // The structural pass has already checked every operand index and target.
    let mut leader=vec![false;code.len()];
    leader[0]=true;
    for (i,loc) in code.iter().enumerate(){
        match loc.instruction{
            Jump(t)|JumpFalse(t)=>{leader[t]=true;if i+1<code.len(){leader[i+1]=true;}},
            Halt|Return|Trap=>{if i+1<code.len(){leader[i+1]=true;}},
            _=>{}
        }
    }
    let starts:Vec<usize>=leader.iter().enumerate().filter_map(|(i,b)|b.then_some(i)).collect();
    let mut block_at=vec![0usize;code.len()];
    for (id,&start) in starts.iter().enumerate(){
        block_at[start..starts.get(id+1).copied().unwrap_or(code.len())].fill(id);
    }
    let mut states:Vec<Option<State>>=vec![None;starts.len()];
    let mut queued=vec![false;starts.len()];
    let mut initial=State{locals:vec![None;body.slots],stack:Vec::new()};
    for (slot,ty) in initial.locals.iter_mut().zip(&body.params){*slot=Some(*ty);}
    states[0]=Some(initial);
    let mut cells=body.slots;
    let mut pending=vec![0usize];queued[0]=true;
    let mut max_stack=0;
    while let Some(id)=pending.pop(){
        queued[id]=false;
        let start=starts[id];let end=starts.get(id+1).copied().unwrap_or(code.len());
        let mut state=states[id].as_ref().expect("queued block has state").clone();
        charge(work,state.locals.len()+state.stack.len()+1,&code[start])?;
        let mut successors=[None,None];
        for (pc,loc) in code.iter().enumerate().take(end).skip(start){
            charge(work,1,loc)?;
            let err=|s:&str|Diagnostic::new(loc.span,s);
            let pop=|s:&mut State|s.stack.pop().ok_or_else(||err("invalid stack effect"));
            match &loc.instruction{
                Push(v)=>state.stack.push(v.ty()),
                Load(i)=>state.stack.push(state.locals[*i].ok_or_else(||err("local not definitely initialized"))?),
                Store(i)=>{
                    let ty=pop(&mut state)?;
                    if state.locals[*i].is_some_and(|old|old!=ty){return Err(err("local type changed"));}
                    state.locals[*i]=Some(ty);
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
                Index=>{
                    if pop(&mut state)?!=Type::Int{return Err(err("array index must be int"));}
                    let Type::Array(element)=pop(&mut state)? else{return Err(err("index requires array"));};
                    state.stack.push(element.ty());
                }
                Length=>{
                    if !matches!(pop(&mut state)?,Type::Array(_)){return Err(err("len requires array"));}
                    state.stack.push(Type::Int);
                }
                Jump(t)=>{successors[0]=Some(*t);break;}
                JumpFalse(t)=>{
                    if pop(&mut state)?!=Type::Bool{return Err(err("branch condition must be bool"));}
                    successors=[Some(*t),Some(pc+1)];break;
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
            if pc+1==end{successors[0]=Some(end);}
        }
        let loc=&code[end-1];
        for target in successors.into_iter().flatten(){
            if target>=code.len(){return Err(Diagnostic::new(loc.span,"control flow falls off program"));}
            let next=block_at[target];
            charge(work,state.locals.len()+state.stack.len()+1,loc)?;
            let changed=if let Some(old)=&mut states[next]{
                if old.stack!=state.stack{return Err(Diagnostic::new(loc.span,"inconsistent operand stack types at join"));}
                let mut changed=false;
                for (a,b) in old.locals.iter_mut().zip(&state.locals){
                    match (*a,*b){
                        (Some(x),Some(y)) if x!=y=>return Err(Diagnostic::new(loc.span,"inconsistent local types at join")),
                        (Some(_),None)=>{*a=None;changed=true;}
                        _=>{}
                    }
                }
                changed
            }else{
                cells=cells.checked_add(state.locals.len()+state.stack.len()).filter(|n|*n<=MAX_STATE_CELLS).ok_or_else(||Diagnostic::new(loc.span,"type analysis memory limit exceeded"))?;
                states[next]=Some(state.clone());true
            };
            if changed&&!queued[next]{queued[next]=true;pending.push(next);}
        }
    }
    Ok(max_stack)
}
