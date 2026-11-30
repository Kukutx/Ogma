//! Pruned SSA for verified local slots, leaving the operand stack and
//! executable bytecode unchanged. All indices refer to the original body.
use ogma_bytecode::{cfg::Graph,Instruction,Program,Type};
use ogma_diagnostics::{Diagnostic,Span};

const MAX_WORK:usize=16*1024*1024;
const MAX_ITEMS:usize=1_000_000;
pub type ValueId=usize;
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Origin{Parameter,Store{pc:usize},Phi{block:usize}}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct Version{pub slot:usize,pub ty:Type,pub origin:Origin}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct Incoming{
    /// None is the synthetic incoming edge for function parameters at entry.
    pub predecessor:Option<usize>,pub value:ValueId,
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Phi{pub block:usize,pub slot:usize,pub value:ValueId,pub incoming:Vec<Incoming>}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum AccessKind{Load,Store}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct Access{pub pc:usize,pub kind:AccessKind,pub value:ValueId}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct LocalSsa{
    /// ValueId is the index in versions. Each version has one definition.
    pub versions:Vec<Version>,
    /// Original block IDs, then slot order. Inputs are sorted by predecessor.
    pub phis:Vec<Phi>,
    /// Reachable Load and Store instructions, in original PC order.
    pub accesses:Vec<Access>,
}
fn error(message:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},message)}
fn charge(work:&mut usize,n:usize)->Result<(),Diagnostic>{
    *work=work.checked_sub(n).ok_or_else(||error("local SSA work limit exceeded"))?;Ok(())
}
fn define(versions:&mut Vec<Version>,types:&[Option<Type>],slot:usize,origin:Origin)->Result<ValueId,Diagnostic>{
    if versions.len()>=MAX_ITEMS{return Err(error("local SSA version limit exceeded"));}
    let ty=types[slot].ok_or_else(||error("missing verified local type"))?;
    let id=versions.len();versions.push(Version{slot,ty,origin});Ok(id)
}
fn incoming(phi:&mut Phi,predecessor:Option<usize>,current:&[Option<ValueId>],count:&mut usize)->Result<(),Diagnostic>{
    if *count>=MAX_ITEMS{return Err(error("local SSA incoming limit exceeded"));}
    let value=current[phi.slot].ok_or_else(||error("missing live definition on incoming edge"))?;
    phi.incoming.push(Incoming{predecessor,value});*count+=1;Ok(())
}
/// Compute pruned local SSA for a single verified body. Phi candidates are
/// restricted to live-in slots; parameters have a synthetic entry edge.
/// All renaming uses a bounded explicit dominator-tree stack.
pub fn build(program:&Program,body_id:usize)->Result<LocalSsa,Diagnostic>{
    build_with_budget(program,body_id,MAX_WORK)
}
/// The budget covers liveness, dominance, frontiers, types and renaming.
pub fn build_with_budget(program:&Program,body_id:usize,mut budget:usize)->Result<LocalSsa,Diagnostic>{
    build_with_graph(program,body_id,&mut budget).map(|(ssa,_)|ssa)
}
/// The combined stack/local builder consumes the same block numbering and
/// graph, rather than constructing a second graph from identical bytecode.
pub(crate) fn build_with_graph(program:&Program,body_id:usize,remaining:&mut usize)->Result<(LocalSsa,Graph),Diagnostic>{
    let allowance=(*remaining).min(MAX_WORK);
    let mut work=allowance;
    let result=build_impl(program,body_id,&mut work);
    *remaining-=allowance-work;
    result
}
fn build_impl(program:&Program,body_id:usize,work:&mut usize)->Result<(LocalSsa,Graph),Diagnostic>{
    let body=program.bodies().get(body_id).ok_or_else(||error("invalid local SSA body"))?;
    if body.slots>MAX_ITEMS||body.code.len()>MAX_ITEMS{return Err(error("local SSA body limit exceeded"));}
    // A verified body with no local slots has no local definitions, uses
    // or phi nodes. Charge only actual graph construction in this case.
    if body.slots==0{
        let graph=Graph::build_with_remaining(&body.code,work)?;
        return Ok((LocalSsa{versions:Vec::new(),phis:Vec::new(),accesses:Vec::new()},graph));
    }
    charge(work,body.slots.checked_add(body.code.len()).ok_or_else(||error("local SSA size overflow"))?)?;
    let (graph,live)=crate::liveness::analyze_reachable(body,work).ok_or_else(||error("local SSA liveness limit exceeded"))?;
    let (dom,frontiers)=graph.dominance_and_frontiers_with_remaining(work)?;
    let blocks=graph.blocks();let n=blocks.len();
    charge(work,n)?;
    let types=program.local_types_with_budget(body_id,work)?;
    let mut defs=vec![Vec::<usize>::new();body.slots];
    for entries in defs.iter_mut().take(body.params.len()){entries.push(0);}
    // Ascending block order deduplicates definitions within the same block.
    for (id,block) in blocks.iter().enumerate(){
        charge(work,1)?;
        if frontiers.frontier(id).is_none(){continue;}
        charge(work,block.end-block.start)?;
        for loc in &body.code[block.start..block.end]{
            if let Instruction::Store(slot)=loc.instruction{
                if defs[slot].last()!=Some(&id){defs[slot].push(id);}
            }
        }
    }
    let mut versions=Vec::new();
    let mut current=vec![None;body.slots];
    for (slot,value) in current.iter_mut().enumerate().take(body.params.len()){
        *value=Some(define(&mut versions,&types,slot,Origin::Parameter)?);
    }
    let mut phis=vec![Vec::<Phi>::new();n];
    // Reuse epoch-tagged worklist marks across slots instead of clearing a
    // dense block-by-slot matrix. A placed phi is itself a definition.
    let mut scheduled=vec![0usize;n];let mut placed=vec![0usize;n];
    let mut pending=Vec::new();
    for (slot,definitions) in defs.iter().enumerate(){
        charge(work,1)?;
        let epoch=slot+1;
        for &id in definitions{
            charge(work,1)?;
            scheduled[id]=epoch;pending.push(id);
        }
        while let Some(id)=pending.pop(){
            charge(work,1)?;
            for &target in frontiers.frontier(id).ok_or_else(||error("missing reachable frontier"))?{
                charge(work,1)?;
                if placed[target]==epoch||live[target][slot/64]&(1u64<<(slot%64))==0{continue;}
                placed[target]=epoch;
                let value=define(&mut versions,&types,slot,Origin::Phi{block:target})?;
                phis[target].push(Phi{block:target,slot,value,incoming:Vec::new()});
                if scheduled[target]!=epoch{scheduled[target]=epoch;pending.push(target);}
            }
        }
    }
    drop(defs);drop(scheduled);drop(placed);drop(live);
    let mut incoming_count=0;
    for phi in &mut phis[0]{charge(work,1)?;incoming(phi,None,&current,&mut incoming_count)?;}
    let mut children=vec![Vec::<usize>::new();n];
    for &id in dom.reverse_postorder().iter().skip(1){
        charge(work,1)?;
        children[dom.immediate_dominator(id).ok_or_else(||error("missing local SSA dominator"))?].push(id);
    }
    // All phi versions are assigned before walking any edge. A predecessor
    // can therefore record the incoming value even before its target block
    // has been visited. Undo restores the previous dominating definitions.
    enum Visit{Enter(usize),Leave(usize)}
    let mut visits=vec![Visit::Enter(0)];
    let mut undo=Vec::<(usize,Option<ValueId>)>::new();
    let mut accesses=vec![None;body.code.len()];
    while let Some(visit)=visits.pop(){
        charge(work,1)?;
        match visit{
            Visit::Leave(checkpoint)=>{
                while undo.len()>checkpoint{
                    charge(work,1)?;
                    let (slot,old)=undo.pop().ok_or_else(||error("invalid local SSA undo"))?;
                    current[slot]=old;
                }
            }
            Visit::Enter(id)=>{
                let checkpoint=undo.len();
                for phi in &phis[id]{
                    charge(work,1)?;
                    undo.push((phi.slot,current[phi.slot].replace(phi.value)));
                }
                let block=&blocks[id];
                for pc in block.start..block.end{
                    charge(work,1)?;
                    let access=match body.code[pc].instruction{
                        Instruction::Load(slot)=>Some(Access{pc,kind:AccessKind::Load,
                            value:current[slot].ok_or_else(||error("missing dominating local definition"))?}),
                        Instruction::Store(slot)=>{
                            let value=define(&mut versions,&types,slot,Origin::Store{pc})?;
                            undo.push((slot,current[slot].replace(value)));
                            Some(Access{pc,kind:AccessKind::Store,value})
                        }
                        _=>None,
                    };
                    accesses[pc]=access;
                }
                for (edge,pc) in block.successors.iter().copied().enumerate(){
                    if let Some(pc)=pc{
                        if edge!=0&&block.successors[0]==Some(pc){continue;}
                        let next=graph.block_at(pc).ok_or_else(||error("invalid local SSA successor"))?;
                        for phi in &mut phis[next]{
                            charge(work,1)?;incoming(phi,Some(id),&current,&mut incoming_count)?;
                        }
                    }
                }
                visits.push(Visit::Leave(checkpoint));
                for &child in children[id].iter().rev(){visits.push(Visit::Enter(child));}
            }
        }
    }
    let mut result=Vec::new();
    for mut phi in phis.into_iter().flatten(){
        let len=phi.incoming.len();
        if len==0{return Err(error("local SSA phi has no incoming values"));}
        let log=usize::BITS as usize-len.leading_zeros() as usize;
        charge(work,len.checked_mul(log+1).ok_or_else(||error("local SSA work overflow"))?)?;
        phi.incoming.sort_unstable_by_key(|i|i.predecessor);
        result.push(phi);
    }
    Ok((LocalSsa{versions,phis:result,accesses:accesses.into_iter().flatten().collect()},graph))
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Body,Located,Value,VerifyLimits,Op};
    fn code(ops:Vec<Instruction>)->Vec<Located>{ops.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect()}
    #[test]fn slotless_bodies_do_not_spend_dominance_or_liveness_budget(){
        use Instruction::*;
        let p=Program::new(code(vec![Jump(1),Jump(2),Halt]),0,VerifyLimits::default()).unwrap();
        let mut work=6;
        let (ssa,graph)=build_with_graph(&p,0,&mut work).unwrap();
        assert_eq!(work,0);
        assert!(ssa.versions.is_empty()&&ssa.phis.is_empty()&&ssa.accesses.is_empty());
        assert_eq!(graph.blocks().len(),3);
        assert!(build_with_budget(&p,0,5).is_err());
    }
    #[test]fn unreachable_blocks_do_not_consume_dense_liveness_capacity(){
        use Instruction::*;
        let dead=600usize;
        let mut ops=vec![Jump(dead+1)];
        ops.extend((0..dead).map(|_|Halt));
        ops.extend([Push(Value::Int(42)),Store(0),Load(0),Print,Halt]);
        let p=Program::new(code(ops),65_536,VerifyLimits::default()).unwrap();
        let body=&p.bodies()[0];
        let mut work=MAX_WORK;
        assert!(crate::liveness::analyze(body,&mut work).is_none());
        let mut work=MAX_WORK;
        let (graph,live)=crate::liveness::analyze_reachable(body,&mut work).unwrap();
        assert_eq!(graph.blocks().len(),dead+2);
        assert_eq!(live.iter().filter(|bits|!bits.is_empty()).count(),2);
        let s=build(&p,0).unwrap();
        assert!(s.phis.is_empty());
        assert_eq!(s.versions.len(),1);
        assert_eq!(s.accesses.len(),2);
        assert_eq!(s.accesses[0].value,s.accesses[1].value);
        assert_eq!(s.accesses[1].pc,dead+3);
        assert!(build_with_budget(&p,0,1).is_err());
    }
    #[test]fn diamond_merges_live_locals_but_not_dead_definitions(){
        use Instruction::*;
        let p=Program::new(code(vec![
            Push(Value::Bool(true)),JumpFalse(7),
            Push(Value::Int(1)),Store(0),Push(Value::Int(9)),Store(1),Jump(11),
            Push(Value::Int(2)),Store(0),Push(Value::Int(8)),Store(1),
            Load(0),Print,Halt,
            Push(Value::Int(99)),Store(0),Halt,
        ]),2,VerifyLimits::default()).unwrap();
        let s=build(&p,0).unwrap();
        assert_eq!(s.phis.len(),1);let phi=&s.phis[0];
        assert_eq!((phi.block,phi.slot),(3,0));assert_eq!(phi.incoming.len(),2);
        let origins:Vec<_>=phi.incoming.iter().map(|i|s.versions[i.value].origin).collect();
        assert_eq!(origins,[Origin::Store{pc:3},Origin::Store{pc:8}]);
        let load=s.accesses.iter().find(|a|a.pc==11).unwrap();
        assert_eq!((load.kind,load.value),(AccessKind::Load,phi.value));
        assert_eq!(s.versions[phi.value].ty,Type::Int);
        assert!(s.accesses.iter().all(|a|a.pc<14));
        assert_eq!(build(&p,0).unwrap(),s);
        assert!(build(&p,1).is_err());assert!(build_with_budget(&p,0,1).is_err());
    }
    #[test]fn entry_loop_phi_includes_parameter_and_backedge_definitions(){
        use Instruction::*;
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:code(vec![Halt])},
            Body{name:"loop".into(),params:vec![Type::Int],result:Some(Type::Int),slots:1,code:code(vec![
                Load(0),Push(Value::Int(0)),Binary(Op::Gt),JumpFalse(9),
                Load(0),Push(Value::Int(1)),Binary(Op::Sub),Store(0),Jump(0),Load(0),Return])},
        ],VerifyLimits::default()).unwrap();
        let s=build(&p,1).unwrap();
        assert_eq!(s.phis.len(),1);let phi=&s.phis[0];
        assert_eq!((phi.block,phi.slot),(0,0));
        assert_eq!(phi.incoming.len(),2);
        assert_eq!(phi.incoming[0].predecessor,None);
        assert_eq!(s.versions[phi.incoming[0].value].origin,Origin::Parameter);
        assert_eq!(phi.incoming[1].predecessor,Some(1));
        assert_eq!(s.versions[phi.incoming[1].value].origin,Origin::Store{pc:7});
        for a in s.accesses.iter().filter(|a|a.kind==AccessKind::Load){assert_eq!(a.value,phi.value);}
        assert!(build(&p,0).unwrap().versions.is_empty());
    }
}
