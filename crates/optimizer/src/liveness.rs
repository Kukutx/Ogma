//! Backward may-liveness for local slots. Dead stores still evaluate their
//! operands and pop the result, preserving faults and external effects.
use crate::{Pass,verify_like};
use ogma_bytecode::{cfg::Graph,Body,Instruction,Program,VerifyLimits};
use ogma_diagnostics::Diagnostic;
const MAX_WORDS:usize=512*1024;
const MAX_WORK:usize=16*1024*1024;
fn charge(work:&mut usize,n:usize)->Option<()>{*work=work.checked_sub(n)?;Some(())}
fn set(bits:&mut[u64],i:usize){bits[i/64]|=1<<(i%64);}
fn clear(bits:&mut[u64],i:usize){bits[i/64]&=!(1<<(i%64));}
fn contains(bits:&[u64],i:usize)->bool{bits[i/64]&(1<<(i%64))!=0}
fn transfer(live:&mut[u64],instruction:&Instruction){
    match instruction{Instruction::Load(i)=>set(live,*i),Instruction::Store(i)=>clear(live,*i),_=>{}}
}
fn outgoing(graph:&Graph,states:&[Vec<u64>],id:usize,live:&mut[u64],work:&mut usize)->Option<()>{
    live.fill(0);charge(work,live.len())?;
    for pc in graph.blocks()[id].successors.into_iter().flatten(){
        // A verified body may contain unreachable fallthrough past its end.
        if let Some(next)=graph.block_at(pc){
            charge(work,live.len())?;
            for (dst,src) in live.iter_mut().zip(&states[next]){*dst|=*src;}
        }
    }
    Some(())
}
fn transform(body:&Body,work:&mut usize)->Option<Body>{
    if body.slots==0{return None;}
    charge(work,body.code.len())?;
    let graph=Graph::build(&body.code).ok()?;
    let blocks=graph.blocks();let words=body.slots.div_ceil(64);
    let count=blocks.len();
    let cells=count.checked_mul(words)?;
    if cells>MAX_WORDS||count>MAX_WORDS{return None;}
    charge(work,cells.checked_add(count)?)?;
    let mut states=vec![vec![0u64;words];count];
    let mut predecessors=vec![Vec::new();count];
    for (id,block) in blocks.iter().enumerate(){
        for pc in block.successors.into_iter().flatten(){
            if let Some(next)=graph.block_at(pc){predecessors[next].push(id);}
        }
    }
    let mut pending:Vec<_>=(0..count).collect();
    let mut queued=vec![true;count];let mut live=vec![0;words];
    while let Some(id)=pending.pop(){
        queued[id]=false;
        outgoing(&graph,&states,id,&mut live,work)?;
        let block=&blocks[id];
        charge(work,block.end-block.start)?;
        for loc in body.code[block.start..block.end].iter().rev(){transfer(&mut live,&loc.instruction);}
        charge(work,words)?;
        if live!=states[id]{
            states[id].copy_from_slice(&live);
            charge(work,predecessors[id].len())?;
            for &pred in &predecessors[id]{
                if !queued[pred]{queued[pred]=true;pending.push(pred);}
            }
        }
    }
    // Complete the analysis before modifying any instruction. A budget
    // failure at any point returns None and retains the original body.
    let mut dead=vec![false;body.code.len()];
    let mut used=vec![false;body.slots];used[..body.params.len()].fill(true);
    for (id,block) in blocks.iter().enumerate(){
        outgoing(&graph,&states,id,&mut live,work)?;
        charge(work,block.end-block.start)?;
        for pc in (block.start..block.end).rev(){
            let instruction=&body.code[pc].instruction;
            match instruction{
                Instruction::Store(i) if !contains(&live,*i)=>dead[pc]=true,
                Instruction::Store(i)|Instruction::Load(i)=>used[*i]=true,
                _=>{}
            }
            transfer(&mut live,instruction);
        }
    }
    charge(work,body.slots)?;
    let mut remap=vec![0;body.slots];let mut slots=0;
    for (i,present) in used.into_iter().enumerate(){if present{remap[i]=slots;slots+=1;}}
    if slots==body.slots&&!dead.iter().any(|d|*d){return None;}
    let mut result=body.clone();
    for (pc,loc) in result.code.iter_mut().enumerate(){
        if dead[pc]{loc.instruction=Instruction::Pop;}
        else if let Instruction::Load(i)|Instruction::Store(i)=&mut loc.instruction{*i=remap[*i];}
    }
    result.slots=slots;Some(result)
}
/// Opt-in because physical slot requirements and resource metrics change.
/// All parameters retain their original indices and type signatures.
#[derive(Default)]
pub struct DeadStores;
impl Pass for DeadStores{
    fn name(&self)->&str{"dead-stores"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let mut work=MAX_WORK;
        let changes:Vec<_>=program.bodies().iter().map(|body|transform(body,&mut work)).collect();
        if changes.iter().all(Option::is_none){program.check_limits(limits)?;return Ok(program.clone());}
        let bodies=changes.into_iter().zip(program.bodies()).map(|(new,old)|new.unwrap_or_else(||old.clone())).collect();
        verify_like(bodies,limits,program)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Located,Value};
    use ogma_diagnostics::Span;
    #[test]fn exhausted_analysis_keeps_original_body(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let p=Program::new(vec![loc(Instruction::Push(Value::Int(1))),loc(Instruction::Store(0)),loc(Instruction::Halt)],1,VerifyLimits::default()).unwrap();
        assert!(transform(&p.bodies()[0],&mut 0).is_none());
        let mut work=MAX_WORK;
        let new=transform(&p.bodies()[0],&mut work).unwrap();
        assert_eq!(new.slots,0);assert!(matches!(new.code[1].instruction,Instruction::Pop));
    }
}
