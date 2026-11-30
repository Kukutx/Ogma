//! Sparse scalar constant propagation over the combined local/stack SSA.
//! Optional executable-edge tracking uses the same monotone sparse solver.
use crate::{local_ssa,stack_ssa,propagation::Constant,Pass,verify_like};
use ogma_bytecode::{eval,Instruction,Op,Program,VerifyLimits};
use ogma_diagnostics::Diagnostic;

const MAX_NODES:usize=1_000_000;
const MAX_EDGES:usize=2_000_000;
const MODULE_WORK:usize=32*1024*1024;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Fact{Pending,Known(Constant),Varying}
impl Fact{
    fn merge(self,other:Self)->Self{
        match (self,other){
            (Self::Pending,b)|(b,Self::Pending)=>b,
            (Self::Known(a),Self::Known(b)) if a==b=>Self::Known(a),
            _=>Self::Varying,
        }
    }
    fn literal(v:&ogma_bytecode::Value)->Self{Constant::of(v).map_or(Self::Varying,Self::Known)}
    fn evaluate(self,f:impl FnOnce(ogma_bytecode::Value)->Result<ogma_bytecode::Value,&'static str>)->Self{
        match self{
            Self::Pending=>Self::Pending,Self::Varying=>Self::Varying,
            Self::Known(v)=>f(v.value()).ok().map_or(Self::Varying,|v|Self::literal(&v)),
        }
    }
}
enum Equation{Seed(Fact),Copy(usize),Promote(usize),Unary(Op,usize),Binary(Op,[usize;2]),Merge(Vec<usize>),Edge{inputs:[usize;2],when:bool},Gate([usize;2])}
impl Equation{
    fn inputs(&self)->&[usize]{
        match self{
            Self::Seed(_)=>&[],
            Self::Copy(a)|Self::Promote(a)|Self::Unary(_,a)=>std::slice::from_ref(a),
            Self::Binary(_,args)|Self::Gate(args)|Self::Edge{inputs:args,..}=>args,
            Self::Merge(args)=>args,
        }
    }
    fn evaluate(&self,facts:&[Fact])->Fact{
        match self{
            Self::Seed(f)=>*f,Self::Copy(a)=>facts[*a],
            Self::Promote(a)=>facts[*a].evaluate(eval::promote),
            Self::Unary(op,a)=>facts[*a].evaluate(|v|eval::unary(*op,v)),
            Self::Binary(op,[a,b])=>match (facts[*a],facts[*b]){
                (Fact::Varying,_)|(_,Fact::Varying)=>Fact::Varying,
                (Fact::Known(a),Fact::Known(b))=>eval::binary(*op,a.value(),b.value()).ok().map_or(Fact::Varying,|v|Fact::literal(&v)),
                _=>Fact::Pending,
            },
            Self::Merge(args)=>args.iter().fold(Fact::Pending,|f,&a|f.merge(facts[a])),
            Self::Edge{inputs:[source,condition],when}=>{
                if facts[*source]==Fact::Pending{return Fact::Pending;}
                match facts[*condition]{
                    Fact::Known(Constant::Bool(b)) if b==*when=>Fact::Known(Constant::Bool(true)),
                    Fact::Known(Constant::Bool(_))|Fact::Pending=>Fact::Pending,
                    _=>Fact::Known(Constant::Bool(true)),
                }
            }
            Self::Gate([edge,value])=>if facts[*edge]==Fact::Pending{Fact::Pending}else{facts[*value]},
        }
    }
}
fn charge(work:&mut usize,n:usize)->Option<()>{*work=work.checked_sub(n)?;Some(())}
#[cfg(test)]
fn replacements(program:&Program,id:usize,budget:usize)->Option<Vec<(usize,Constant)>>{
    replacements_mode(program,id,budget,false)
}
fn add_equation(eqs:&mut Vec<Equation>,equation:Equation,work:&mut usize)->Option<usize>{
    if eqs.len()>=MAX_NODES{return None;}
    charge(work,1)?;
    let id=eqs.len();eqs.push(equation);Some(id)
}
fn replacements_mode(program:&Program,id:usize,budget:usize,conditional:bool)->Option<Vec<(usize,Constant)>>{
    let body=&program.bodies()[id];
    let ssa=stack_ssa::build_with_budget(program,id,budget).ok()?;
    let mut work=budget;
    let offset=ssa.locals.versions.len();
    let count=offset.checked_add(ssa.values.len()).filter(|n|*n<=MAX_NODES)?;
    charge(&mut work,count)?;
    let stack_id=|id:usize|offset+id;
    let mut eqs:Vec<_>=(0..count).map(|_|Equation::Seed(Fact::Varying)).collect();
    // Allocate all stack-argument equations before recording backedges.
    let mut block_at=vec![None;body.code.len()];
    for (i,b) in ssa.blocks.iter().enumerate(){
        charge(&mut work,b.arguments.len().checked_add(1)?)?;
        block_at[b.id]=Some(i);
        for &arg in &b.arguments{eqs[stack_id(arg)]=Equation::Merge(Vec::new());}
    }
    let mut activation=Vec::new();
    let mut edge_nodes=Vec::new();
    if conditional{
        // Reachability is monotone: a block or edge is either pending or
        // executable. A condition changing from constant to varying can
        // activate more edges, but never retract an executable edge.
        for block in &ssa.blocks{
            let eq=if block.id==0{Equation::Seed(Fact::Known(Constant::Bool(true)))}else{Equation::Merge(Vec::new())};
            activation.push(add_equation(&mut eqs,eq,&mut work)?);
            edge_nodes.push([None;2]);
        }
        for (i,block) in ssa.blocks.iter().enumerate(){
            let last=block.operations.last()?;
            for (j,edge) in block.successors.iter().enumerate(){
                let source=activation[i];
                let eq=if block.successors.len()==2&&matches!(body.code[last.pc].instruction,Instruction::JumpFalse(_)){
                    // CFG lists false destination before fallthrough.
                    Equation::Edge{inputs:[source,stack_id(*last.operands.first()?)],when:j==1}
                }else{Equation::Copy(source)};
                let node=add_equation(&mut eqs,eq,&mut work)?;
                edge_nodes[i][j]=Some(node);
                let target=block_at[edge.target]?;
                if target!=0{
                    let Equation::Merge(inputs)=&mut eqs[activation[target]]else{return None;};
                    inputs.push(node);
                }
            }
        }
    }
    for phi in &ssa.locals.phis{
        charge(&mut work,phi.incoming.len())?;
        let mut inputs=Vec::with_capacity(phi.incoming.len());
        for incoming in &phi.incoming{
            let value=if conditional{
                if let Some(pred)=incoming.predecessor{
                    let i=block_at[pred]?;
                    let j=ssa.blocks[i].successors.iter().position(|e|e.target==phi.block)?;
                    add_equation(&mut eqs,Equation::Gate([edge_nodes[i][j]?,incoming.value]),&mut work)?
                }else{incoming.value}
            }else{incoming.value};
            inputs.push(value);
        }
        eqs[phi.value]=Equation::Merge(inputs);
    }
    for (i,block) in ssa.blocks.iter().enumerate(){
        for op in &block.operations{
            charge(&mut work,1)?;
            use Instruction::*;
            let a=||stack_id(op.operands[0]);
            let instruction=&body.code[op.pc].instruction;
            if matches!(instruction,Store(_)){
                let local=op.local?;
                eqs[local.value]=Equation::Copy(a());
            }
            if let Some(result)=op.result{
                let equation=match instruction{
                    Push(v)=>Equation::Seed(Fact::literal(v)),
                    Load(_)=>Equation::Copy(op.local?.value),
                    Promote=>Equation::Promote(a()),
                    Unary(opcode)=>Equation::Unary(*opcode,a()),
                    Binary(opcode)=>Equation::Binary(*opcode,[a(),stack_id(op.operands[1])]),
                    _=>Equation::Seed(Fact::Varying),
                };
                eqs[stack_id(result)]=equation;
            }
        }
        for (j,edge) in block.successors.iter().enumerate(){
            let target=&ssa.blocks[block_at[edge.target]?];
            charge(&mut work,edge.arguments.len().checked_add(1)?)?;
            for (&arg,&input) in target.arguments.iter().zip(&edge.arguments){
                let input=if conditional{
                    add_equation(&mut eqs,Equation::Gate([edge_nodes[i][j]?,stack_id(input)]),&mut work)?
                }else{stack_id(input)};
                let Equation::Merge(inputs)=&mut eqs[stack_id(arg)]else{return None;};
                inputs.push(input);
            }
        }
    }
    // Reverse def-use edges drive the solver. Each lattice cell changes
    // at most twice (pending -> known -> varying); no recursive walks.
    let count=eqs.len();
    let mut users=vec![Vec::<usize>::new();count];
    let mut edges=0usize;
    for (node,equation) in eqs.iter().enumerate(){
        let inputs=equation.inputs();
        edges=edges.checked_add(inputs.len()).filter(|n|*n<=MAX_EDGES)?;
        charge(&mut work,inputs.len().checked_add(1)?)?;
        for &input in inputs{users[input].push(node);}
    }
    let mut facts=vec![Fact::Pending;count];
    let mut pending:Vec<_>=(0..count).rev().collect();
    let mut queued=vec![true;count];
    while let Some(node)=pending.pop(){
        queued[node]=false;
        charge(&mut work,eqs[node].inputs().len().checked_add(1)?)?;
        let next=facts[node].merge(eqs[node].evaluate(&facts));
        if next==facts[node]{continue;}
        facts[node]=next;
        charge(&mut work,users[node].len())?;
        for &user in &users[node]{
            if !queued[user]{queued[user]=true;pending.push(user);}
        }
    }
    // In a verified reachable graph, every real definition has an initial
    // source. If anything remains unresolved, do not trust partial facts.
    if !conditional&&facts.contains(&Fact::Pending){return None;}
    let mut changes=Vec::new();
    for (i,block) in ssa.blocks.iter().enumerate(){
        charge(&mut work,1)?;
        if conditional&&facts[activation[i]]==Fact::Pending{continue;}
        // Pending facts in an executable block mean the solver cannot
        // establish a complete result. Never optimize from partial facts.
        for &arg in &block.arguments{
            charge(&mut work,1)?;
            if facts[stack_id(arg)]==Fact::Pending{return None;}
        }
        for op in &block.operations{
            charge(&mut work,op.operands.len().checked_add(1)?)?;
            if op.operands.iter().any(|&v|facts[stack_id(v)]==Fact::Pending)
                ||op.result.is_some_and(|v|facts[stack_id(v)]==Fact::Pending){return None;}
            if let Some(a)=op.local{
                if facts[a.value]==Fact::Pending{return None;}
                if a.kind==local_ssa::AccessKind::Load{
                    if let Fact::Known(v)=facts[a.value]{changes.push((a.pc,v));}
                }
            }
        }
    }
    Some(changes)
}
/// Opt-in sparse SSA constant propagation. Only local loads are replaced;
/// the defining instructions, traps/faults, calls, and control flow remain.
/// Each changed module is verified again. Budget exhaustion skips a body.
#[derive(Default)]
pub struct SsaConstants;
impl Pass for SsaConstants{
    fn name(&self)->&str{"ssa-constants"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        transform_mode(program,limits,MODULE_WORK,false)
    }
}
/// Opt-in sparse conditional constant propagation. Only executable
/// incoming edges contribute to merges. Rewriting remains limited to
/// local loads; branch conditions and all potentially effectful producers
/// remain in bytecode for subsequent verified control-flow passes.
#[derive(Default)]
pub struct SsaConditionalConstants;
impl Pass for SsaConditionalConstants{
    fn name(&self)->&str{"ssa-conditional-constants"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        transform_mode(program,limits,MODULE_WORK,true)
    }
}
#[cfg(test)]
fn transform_with_budget(program:&Program,limits:VerifyLimits,remaining:usize)->Result<Program,Diagnostic>{
    transform_mode(program,limits,remaining,false)
}
fn transform_mode(program:&Program,limits:VerifyLimits,mut remaining:usize,conditional:bool)->Result<Program,Diagnostic>{
        let mut changes=Vec::with_capacity(program.bodies().len());
        for (id,body) in program.bodies().iter().enumerate(){
            // Bodies without loads cannot benefit from this pass. Do not
            // reserve analysis budget for them, leaving it for later bodies.
            if remaining==0||body.slots==0||!body.code.iter().any(|loc|matches!(loc.instruction,Instruction::Load(_))){
                changes.push(Vec::new());continue;
            }
            // Reserve a deterministic bounded allowance per body. The SSA
            // construction and solver each consume at most this allowance.
            // No module-wide unbounded retry on complex CFGs.
            let allowance=remaining.min(body.code.len().saturating_add(body.slots).saturating_mul(64).saturating_add(1024));
            remaining-=allowance;
            let edits=if allowance==0{Vec::new()}else{replacements_mode(program,id,allowance,conditional).unwrap_or_default()};
            changes.push(edits);
        }
        if changes.iter().all(Vec::is_empty){program.check_limits(limits)?;return Ok(program.clone());}
        let mut bodies=program.bodies().to_vec();
        for (body,edits) in bodies.iter_mut().zip(changes){
            for (pc,v) in edits{body.code[pc].instruction=Instruction::Push(v.value());}
        }
        verify_like(bodies,limits,program)
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Located,Value};
    use ogma_diagnostics::Span;
    fn program(code:Vec<Instruction>,slots:usize)->Program{
        Program::new(code.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect(),slots,VerifyLimits::default()).unwrap()
    }
    #[test]fn unreachable_blocks_do_not_starve_sparse_propagation(){
        use Instruction::*;
        let dead=600usize;
        let mut code=vec![Jump(dead+1)];
        code.extend((0..dead).map(|_|Halt));
        code.extend([Push(Value::Int(42)),Store(0),Load(0),Print,Halt]);
        let p=program(code,65_536);
        for pass in [&SsaConstants as &dyn Pass,&SsaConditionalConstants]{
            let q=pass.transform(&p,VerifyLimits::default()).unwrap();
            assert!(matches!(q.instructions()[dead+3].instruction,Push(Value::Int(42))));
            assert_eq!(q.instructions().len(),p.instructions().len());
        }
    }
    #[test]fn conditional_merges_ignore_only_proven_unexecutable_edges(){
        use Instruction::*;
        let p=program(vec![Push(Value::Bool(true)),JumpFalse(4),Push(Value::Int(7)),Jump(5),Push(Value::Int(9)),
            Store(0),Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![]));
        assert_eq!(replacements_mode(&p,0,10000,true),Some(vec![(6,Constant::Int(7))]));
        let q=SsaConditionalConstants.transform(&p,VerifyLimits::default()).unwrap();
        assert!(matches!(q.instructions()[6].instruction,Push(Value::Int(7))));
        let p=program(vec![Push(Value::Bool(false)),JumpFalse(4),Push(Value::Int(7)),Jump(5),Push(Value::Int(9)),
            Store(0),Load(0),Print,Halt],1);
        assert_eq!(replacements_mode(&p,0,10000,true),Some(vec![(6,Constant::Int(9))]));
        assert!(replacements_mode(&p,0,1,true).is_none());
    }
    #[test]fn changing_loop_condition_activates_additional_edges(){
        use Instruction::*;
        // n starts at zero; after the backedge the condition is no longer
        // constant. The exit and both definitions of x must participate.
        let p=program(vec![Push(Value::Int(0)),Store(0),Push(Value::Int(7)),Store(1),
            Load(0),Push(Value::Int(1)),Binary(Op::Lt),JumpFalse(15),
            Push(Value::Int(9)),Store(1),Load(0),Push(Value::Int(1)),Binary(Op::Add),Store(0),Jump(4),
            Load(1),Print,Halt],2);
        let edits=replacements_mode(&p,0,100000,true).unwrap();
        assert!(!edits.iter().any(|(pc,_)|*pc==15));
        let p=program(vec![Push(Value::Int(0)),Store(0),Load(0),Push(Value::Int(1)),Binary(Op::Add),Store(0),
            Push(Value::Bool(false)),JumpFalse(9),Jump(2),Load(0),Print,Halt],1);
        assert_eq!(replacements_mode(&p,0,100000,true),Some(vec![(2,Constant::Int(0)),(9,Constant::Int(1))]));
    }
    #[test]fn unoptimizable_entry_does_not_starve_later_function(){
        use Instruction::*;
        use ogma_bytecode::{Body,Type};
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let mut entry=Vec::new();
        for _ in 0..100{entry.push(loc(Push(Value::Int(1))));entry.push(loc(Pop));}
        entry.push(loc(Halt));
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:entry},
            Body{name:"f".into(),params:vec![],result:Some(Type::Int),slots:1,code:
                vec![Push(Value::Int(42)),Store(0),Load(0),Return].into_iter().map(loc).collect()},
        ],VerifyLimits::default()).unwrap();
        let q=transform_with_budget(&p,VerifyLimits::default(),2048).unwrap();
        assert!(matches!(q.bodies()[1].code[2].instruction,Push(Value::Int(42))));
    }
    #[test]fn stack_merges_propagate_exact_constants_into_local_versions(){
        use Instruction::*;
        let p=program(vec![Push(Value::Bool(true)),JumpFalse(4),Push(Value::Int(7)),Jump(5),Push(Value::Int(7)),
            Store(0),Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![(6,Constant::Int(7))]));
        assert!(replacements(&p,0,1).is_none());
        let q=SsaConstants.transform(&p,VerifyLimits::default()).unwrap();
        assert!(matches!(q.instructions()[6].instruction,Push(Value::Int(7))));
        let p=program(vec![Push(Value::Bool(true)),JumpFalse(4),Push(Value::Float(0.0)),Jump(5),Push(Value::Float(-0.0)),
            Store(0),Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![]));
    }
    #[test]fn cyclic_phi_propagates_invariant_but_not_induction_value(){
        use Instruction::*;
        let p=program(vec![Push(Value::Int(7)),Store(0),Load(0),Store(0),Push(Value::Bool(false)),JumpFalse(7),Jump(2),
            Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![(2,Constant::Int(7)),(7,Constant::Int(7))]));
        let p=program(vec![Push(Value::Int(0)),Store(0),Load(0),Push(Value::Int(1)),Binary(Op::Add),Store(0),
            Push(Value::Bool(false)),JumpFalse(9),Jump(2),Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![]));
    }
    #[test]fn arithmetic_failure_is_not_replaced_by_a_literal(){
        use Instruction::*;
        let p=program(vec![Push(Value::Int(1)),Push(Value::Int(0)),Binary(Op::Div),Store(0),Load(0),Print,Halt],1);
        assert_eq!(replacements(&p,0,10000),Some(vec![]));
    }
}
