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
    charge(work,live.len())?;live.fill(0);
    for pc in graph.blocks()[id].successors.into_iter().flatten(){
        // A verified body may contain unreachable fallthrough past its end.
        if let Some(next)=graph.block_at(pc){
            charge(work,live.len())?;
            for (dst,src) in live.iter_mut().zip(&states[next]){*dst|=*src;}
        }
    }
    Some(())
}
pub(crate) fn analyze(body:&Body,work:&mut usize)->Option<(Graph,Vec<Vec<u64>>)> {
    analyze_mode(body,work,false)
}
/// SSA only describes reachable instructions. Preserve original block IDs,
/// but do not allocate liveness bitsets or schedule dead blocks for it.
/// Rewriting passes still analyze all blocks for their structural contracts.
pub(crate) fn analyze_reachable(body:&Body,work:&mut usize)->Option<(Graph,Vec<Vec<u64>>)> {
    analyze_mode(body,work,true)
}
fn analyze_mode(body:&Body,work:&mut usize,reachable_only:bool)->Option<(Graph,Vec<Vec<u64>>)> {
    let graph=Graph::build_with_remaining(&body.code,work).ok()?;
    let blocks=graph.blocks();let words=body.slots.div_ceil(64);
    let count=blocks.len();
    if count>MAX_WORDS{return None;}
    // This charge covers the separate active-block mask, not the graph.
    charge(work,count)?;
    let active=if reachable_only{
        // Reachability visits each block and at most two outgoing edges.
        charge(work,count.checked_mul(3)?)?;
        graph.reachable().ok()?
    }else{vec![true;count]};
    let active_count=active.iter().filter(|&&a|a).count();
    let cells=active_count.checked_mul(words)?;
    if cells>MAX_WORDS{return None;}
    // Account for block-indexed arrays, predecessor traversal and the
    // reusable transfer scratch before allocating them.
    charge(work,cells.checked_add(count.checked_mul(4)?)?.checked_add(words)?)?;
    let mut states:Vec<_>=active.iter().map(|&a|if a{vec![0u64;words]}else{Vec::new()}).collect();
    let mut predecessors=vec![Vec::new();count];
    for (id,block) in blocks.iter().enumerate(){
        if !active[id]{continue;}
        for pc in block.successors.into_iter().flatten(){
            if let Some(next)=graph.block_at(pc){predecessors[next].push(id);}
        }
    }
    let mut pending:Vec<_>=active.iter().enumerate().filter_map(|(id,&a)|a.then_some(id)).collect();
    let mut queued=active;let mut live=vec![0;words];
    while let Some(id)=pending.pop(){
        queued[id]=false;
        outgoing(&graph,&states,id,&mut live,work)?;
        let block=&blocks[id];
        charge(work,block.end-block.start)?;
        for loc in body.code[block.start..block.end].iter().rev(){transfer(&mut live,&loc.instruction);}
        charge(work,words)?;
        if live!=states[id]{
            charge(work,words.checked_add(predecessors[id].len())?)?;
            states[id].copy_from_slice(&live);
            for &pred in &predecessors[id]{
                if !queued[pred]{queued[pred]=true;pending.push(pred);}
            }
        }
    }
    Some((graph,states))
}
fn transform(body:&Body,work:&mut usize)->Option<Body>{
    if body.slots==0{return None;}
    let (graph,states)=analyze(body,work)?;
    let blocks=graph.blocks();
    let words=body.slots.div_ceil(64);
    charge(work,words.checked_add(body.code.len())?.checked_add(body.slots)?)?;
    let mut live=vec![0;words];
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
    charge(work,body.code.len())?;
    if slots==body.slots&&!dead.iter().any(|d|*d){return None;}
    charge(work,body.code.len())?;
    let mut result=body.clone();
    for (pc,loc) in result.code.iter_mut().enumerate(){
        if dead[pc]{loc.instruction=Instruction::Pop;}
        else if let Instruction::Load(i)|Instruction::Store(i)=&mut loc.instruction{*i=remap[*i];}
    }
    result.slots=slots;Some(result)
}
// Changed bodies have already paid for their own instruction copies.
// Admit the remaining unchanged body materialization before copying any.
fn finish_changes(program:&Program,limits:VerifyLimits,changes:Vec<Option<Body>>,work:&mut usize)->Result<Program,Diagnostic>{
    if changes.iter().all(Option::is_none){program.check_limits(limits)?;return Ok(program.clone());}
    let unchanged=changes.iter().zip(program.bodies()).filter(|(new,_)|new.is_none())
        .try_fold(0usize,|sum,(_,old)|sum.checked_add(old.code.len()));
    if unchanged.and_then(|n|charge(work,n)).is_none(){
        program.check_limits(limits)?;return Ok(program.clone());
    }
    let bodies=changes.into_iter().zip(program.bodies()).map(|(new,old)|new.unwrap_or_else(||old.clone())).collect();
    verify_like(bodies,limits,program)
}
fn dead_stores_with_budget(program:&Program,limits:VerifyLimits,mut work:usize)->Result<Program,Diagnostic>{
    if charge(&mut work,program.bodies().len()).is_none(){program.check_limits(limits)?;return Ok(program.clone());}
    let changes=program.bodies().iter().map(|body|transform(body,&mut work)).collect();
    finish_changes(program,limits,changes,&mut work)
}
/// Opt-in because physical slot requirements and resource metrics change.
/// All parameters retain their original indices and type signatures.
#[derive(Default)]
pub struct DeadStores;
impl Pass for DeadStores{
    fn name(&self)->&str{"dead-stores"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        dead_stores_with_budget(program,limits,MAX_WORK)
    }
}
/// Conservative live-interval packing. Live-in/out values cover their
/// entire block, and every explicit load/store covers its own instruction.
/// This includes back edges, so a loop-carried local cannot be overwritten
/// by a later store on the next iteration.
fn pack(body:&Body,types:&[Option<ogma_bytecode::Type>],work:&mut usize)->Option<Body>{
    use std::{cmp::Reverse,collections::BinaryHeap};
    use ogma_bytecode::{Scalar,MAX_ARRAY_RANK};
    if body.slots<=body.params.len(){return None;}
    let (graph,states)=analyze(body,work)?;
    charge(work,body.slots)?;
    let mut intervals=vec![None::<(usize,usize)>;body.slots];
    let mut extend=|slot:usize,start:usize,end:usize|{
        let interval=&mut intervals[slot];
        *interval=Some(match *interval{Some((a,b))=>(a.min(start),b.max(end)),None=>(start,end)});
    };
    charge(work,body.slots.div_ceil(64))?;
    let mut live=vec![0;body.slots.div_ceil(64)];
    for (id,block) in graph.blocks().iter().enumerate(){
        outgoing(&graph,&states,id,&mut live,work)?;
        charge(work,live.len())?;
        for (i,(a,b)) in states[id].iter().zip(&live).enumerate(){
            let mut bits=*a|*b;
            while bits!=0{
                charge(work,1)?;
                let bit=bits.trailing_zeros() as usize;
                extend(i*64+bit,block.start,block.end-1);
                bits&=bits-1;
            }
        }
        charge(work,block.end-block.start)?;
        for pc in block.start..block.end{
            if let Instruction::Load(i)|Instruction::Store(i)=body.code[pc].instruction{extend(i,pc,pc);}
        }
    }
    charge(work,body.slots)?;
    let mut order:Vec<_>=intervals.into_iter().enumerate().skip(body.params.len())
        .filter_map(|(slot,range)|range.map(|(start,end)|(start,end,slot))).collect();
    let log=usize::BITS as usize-order.len().max(1).leading_zeros() as usize;
    charge(work,order.len().checked_mul(log+1)?)?;
    order.sort_unstable();
    charge(work,body.slots)?;
    let mut remap:Vec<_>=(0..body.slots).collect();
    let mut slots=body.params.len();
    let mut heaps:[BinaryHeap<Reverse<(usize,usize)>>;5*(MAX_ARRAY_RANK as usize+1)]=std::array::from_fn(|_|BinaryHeap::new());
    for (start,end,old) in order{
        // At most one heap pop and one push per interval.
        charge(work,2*log+1)?;
        let physical=if let Some(ty)=types[old]{
            let (base,rank)=ty.base_rank();
            let class=rank as usize*5+match base{Scalar::Int=>0,Scalar::Float=>1,Scalar::Bool=>2,Scalar::Char=>3,Scalar::String=>4};
            let heap=&mut heaps[class];
            let slot=if heap.peek().is_some_and(|Reverse((last,_))|*last<start){
                heap.pop()?.0.1
            }else{let slot=slots;slots+=1;slot};
            heap.push(Reverse((end,slot)));slot
        }else{
            // The verifier knows no type for unreachable-only references.
            // Keep their identities separate rather than guessing a type.
            let slot=slots;slots+=1;slot
        };
        remap[old]=physical;
    }
    if slots>=body.slots{return None;}
    charge(work,body.code.len())?;
    let mut result=body.clone();
    for loc in &mut result.code{
        if let Instruction::Load(i)|Instruction::Store(i)=&mut loc.instruction{*i=remap[*i];}
    }
    result.slots=slots;Some(result)
}
/// Opt-in local slot reuse after verified liveness analysis. Parameters
/// remain pinned, and only identical static types may share a slot.
#[derive(Default)]
pub struct SlotPacking;
impl Pass for SlotPacking{
    fn name(&self)->&str{"slot-packing"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        slot_packing_with_budget(program,limits,MAX_WORK)
    }
}
fn slot_packing_with_budget(program:&Program,limits:VerifyLimits,mut work:usize)->Result<Program,Diagnostic>{
        if charge(&mut work,program.bodies().len()).is_none(){program.check_limits(limits)?;return Ok(program.clone());}
        let mut changes=Vec::with_capacity(program.bodies().len());
        for (id,body) in program.bodies().iter().enumerate(){
            let changed=if body.slots>body.params.len()&&work>0{
                // An optional pass must not replenish the global work
                // allowance during type recovery or publish partial analysis.
                match program.local_types_with_budget(id,&mut work){
                    Ok(types)=>pack(body,&types,&mut work),
                    Err(_)=>None,
                }
            }else{None};
            changes.push(changed);
        }
        finish_changes(program,limits,changes,&mut work)
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Located,Value};
    use ogma_diagnostics::Span;
    #[test]fn liveness_and_rewrite_charge_before_touching_scratch_or_copying(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let p=Program::new(vec![loc(Instruction::Push(Value::Int(1))),loc(Instruction::Store(0)),loc(Instruction::Halt)],64,VerifyLimits::default()).unwrap();
        let body=&p.bodies()[0];
        let graph=Graph::build(&body.code).unwrap();
        let mut live=[u64::MAX];
        assert!(outgoing(&graph,&[vec![0]],0,&mut live,&mut 0).is_none());
        assert_eq!(live,[u64::MAX]);
        let mut work=MAX_WORK;
        analyze(body,&mut work).unwrap();
        let analysis=MAX_WORK-work;
        let mut short=analysis;
        assert!(transform(body,&mut short).is_none());
        let mut full=MAX_WORK;
        let result=transform(body,&mut full).unwrap();
        assert_eq!(result.slots,0);
        let consumed=MAX_WORK-full;
        let mut exact=consumed;
        assert!(transform(body,&mut exact).is_some());assert_eq!(exact,0);
        let mut one_short=consumed-1;
        assert!(transform(body,&mut one_short).is_none());
        let types=p.local_types(0).unwrap();
        let mut full=MAX_WORK;
        let result=pack(body,&types,&mut full).unwrap();assert_eq!(result.slots,1);
        let consumed=MAX_WORK-full;
        let mut exact=consumed;
        assert!(pack(body,&types,&mut exact).is_some());assert_eq!(exact,0);
        let mut one_short=consumed-1;
        assert!(pack(body,&types,&mut one_short).is_none());
    }
    #[test]fn final_module_copy_is_admitted_by_both_liveness_passes(){
        use ogma_bytecode::Type;
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:64,
                code:vec![loc(Instruction::Push(Value::Int(1))),loc(Instruction::Store(0)),loc(Instruction::Halt)]},
            Body{name:"unchanged".into(),params:vec![],result:Some(Type::Int),slots:0,
                code:vec![loc(Instruction::Push(Value::Int(2))),loc(Instruction::Return)]},
        ],limits).unwrap();
        let body=&p.bodies()[0];
        let mut work=MAX_WORK;
        transform(body,&mut work).unwrap();
        let dead_cost=MAX_WORK-work+2+2;
        let mut work=MAX_WORK;
        let types=p.local_types_with_budget(0,&mut work).unwrap();
        pack(body,&types,&mut work).unwrap();
        let pack_cost=MAX_WORK-work+2+2;
        for (pass,cost,slots) in [
            (dead_stores_with_budget as fn(&Program,VerifyLimits,usize)->Result<Program,Diagnostic>,dead_cost,0),
            (slot_packing_with_budget,pack_cost,1),
        ]{
            let short=pass(&p,limits,cost-1).unwrap();
            assert!(std::ptr::eq(p.bodies(),short.bodies()));
            let full=pass(&p,limits,cost).unwrap();
            assert_eq!(full.bodies()[0].slots,slots);
            assert_eq!(full.bodies()[1].code.len(),2);
        }
    }
    #[test]fn exhausted_analysis_keeps_original_body(){
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let p=Program::new(vec![loc(Instruction::Push(Value::Int(1))),loc(Instruction::Store(0)),loc(Instruction::Halt)],1,VerifyLimits::default()).unwrap();
        assert!(transform(&p.bodies()[0],&mut 0).is_none());
        let mut work=MAX_WORK;
        let new=transform(&p.bodies()[0],&mut work).unwrap();
        assert_eq!(new.slots,0);assert!(matches!(new.code[1].instruction,Instruction::Pop));
    }
}
