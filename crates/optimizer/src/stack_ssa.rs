//! Typed stack SSA with explicit block arguments and edge operands.
//! Local SSA versions remain a separate namespace, connected at loads/stores.
//! This is an analysis representation, not an executable or lowering pass.
use crate::local_ssa::{self,Access,AccessKind,LocalSsa};
use ogma_bytecode::{types,Instruction,Program,Type};
use ogma_diagnostics::{Diagnostic,Span};

const MAX_WORK:usize=16*1024*1024;
const MAX_VALUES:usize=1_000_000;
const MAX_OPERANDS:usize=2_000_000;
pub type ValueId=usize;
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Origin{Instruction{pc:usize},Argument{block:usize,index:usize}}
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct Value{pub ty:Type,pub origin:Origin}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Operation{
    pub pc:usize,
    /// Operand order is original stack order (left/first argument first).
    pub operands:Vec<ValueId>,
    pub result:Option<ValueId>,
    pub local:Option<Access>,
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Edge{pub target:usize,pub arguments:Vec<ValueId>}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Block{
    pub id:usize,pub arguments:Vec<ValueId>,pub operations:Vec<Operation>,
    /// Original CFG successor order; identical destinations occur once.
    pub successors:Vec<Edge>,
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct StackSsa{
    pub locals:LocalSsa,
    /// Stack ValueId and local_ssa::ValueId are separate namespaces.
    pub values:Vec<Value>,
    /// Reachable blocks in ascending original block-ID order.
    pub blocks:Vec<Block>,
}
fn error(message:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},message)}
fn charge(work:&mut usize,n:usize)->Result<(),Diagnostic>{
    *work=work.checked_sub(n).ok_or_else(||error("stack SSA work limit exceeded"))?;Ok(())
}
fn define(values:&mut Vec<Value>,ty:Type,origin:Origin)->Result<ValueId,Diagnostic>{
    if values.len()==MAX_VALUES{return Err(error("stack SSA value limit exceeded"));}
    let id=values.len();values.push(Value{ty,origin});Ok(id)
}
fn retain_operands(count:&mut usize,n:usize,work:&mut usize)->Result<(),Diagnostic>{
    *count=count.checked_add(n).filter(|n|*n<=MAX_OPERANDS).ok_or_else(||error("stack SSA operand limit exceeded"))?;
    charge(work,n)
}
/// Build a typed def-use representation of all reachable instructions.
/// Every nonempty incoming stack has explicit block arguments, even at
/// single-predecessor blocks. Loop backedges therefore need no renaming
/// fixpoint or recursive traversal. Types agree by bytecode verification.
pub fn build(program:&Program,body_id:usize)->Result<StackSsa,Diagnostic>{
    build_with_budget(program,body_id,MAX_WORK)
}
/// Stack and local analyses consume a single bounded work allowance.
pub fn build_with_budget(program:&Program,body_id:usize,mut budget:usize)->Result<StackSsa,Diagnostic>{
    build_with_remaining(program,body_id,&mut budget)
}
pub(crate) fn build_with_remaining(program:&Program,body_id:usize,remaining:&mut usize)->Result<StackSsa,Diagnostic>{
    let allowance=(*remaining).min(MAX_WORK);
    let mut work=allowance;
    let result=build_impl(program,body_id,&mut work);
    *remaining-=allowance-work;
    result
}
fn build_impl(program:&Program,body_id:usize,work:&mut usize)->Result<StackSsa,Diagnostic>{
    let body=program.bodies().get(body_id).ok_or_else(||error("invalid stack SSA body"))?;
    if body.code.len()>MAX_VALUES||body.slots>MAX_VALUES{return Err(error("stack SSA body limit exceeded"));}
    charge(work,body.code.len())?;
    let (locals,graph)=local_ssa::build_with_graph(program,body_id,work)?;
    let n=graph.blocks().len();charge(work,n)?;
    let mut local_at=vec![None;body.code.len()];
    for access in &locals.accesses{charge(work,1)?;local_at[access.pc]=Some(*access);}
    let mut values=Vec::<Value>::new();
    let mut arguments=vec![None::<Vec<ValueId>>;n];arguments[0]=Some(Vec::new());
    let mut blocks=vec![None::<Block>;n];
    let mut pending=vec![0usize];
    let mut retained=0usize;
    while let Some(id)=pending.pop(){
        charge(work,1)?;
        let args=arguments[id].as_ref().ok_or_else(||error("missing stack SSA arguments"))?;
        charge(work,args.len())?;
        let mut stack=args.clone();
        let block=&graph.blocks()[id];
        // Admit the complete operation vector before reserving it.
        charge(work,block.end-block.start)?;
        let mut operations=Vec::with_capacity(block.end-block.start);
        for pc in block.start..block.end{
            let instruction=&body.code[pc].instruction;
            let local=local_at[pc];
            use Instruction::*;
            let count=match instruction{
                Push(_)|Load(_)|Jump(_)|Halt=>0,
                Store(_)|Promote|Unary(_)|Length|JumpFalse(_)|Pop|Print|Return=>1,
                Binary(_)|Index=>2,
                MakeArray(_,n)|MakeNestedArray(_,n)=>*n,
                Call(target)=>program.bodies()[*target].params.len(),
                HostCall(sig)=>sig.params.len(),
                Trap=>return Err(error("reachable trap in verified stack SSA")),
            };
            let start=stack.len().checked_sub(count).ok_or_else(||error("invalid stack SSA operand count"))?;
            retain_operands(&mut retained,count,work)?;
            let operands=stack.split_off(start);
            let ty=|i:usize|values[operands[i]].ty;
            let local_ty=|kind:AccessKind|->Result<Type,Diagnostic>{
                let access=local.filter(|a|a.kind==kind).ok_or_else(||error("missing local SSA access"))?;
                Ok(locals.versions[access.value].ty)
            };
            let result_ty=match instruction{
                Push(v)=>Some(v.ty()),
                Load(_)=>Some(local_ty(AccessKind::Load)?),
                Store(_)=>{
                    if local_ty(AccessKind::Store)?!=ty(0){return Err(error("inconsistent local SSA store type"));}
                    None
                }
                Promote=>Some(Type::Float),
                Unary(op)=>Some(types::unary(*op,ty(0)).ok_or_else(||error("invalid stack SSA unary type"))?),
                Binary(op)=>Some(types::binary(*op,ty(0),ty(1)).ok_or_else(||error("invalid stack SSA binary type"))?),
                MakeArray(element,_)=>Some(Type::Array(*element)),
                MakeNestedArray(element,_)=>Some(Type::array_of(*element).ok_or_else(||error("invalid stack SSA array type"))?),
                Index=>Some(ty(0).array_element().ok_or_else(||error("invalid stack SSA index type"))?),
                Length=>Some(Type::Int),
                Call(target)=>Some(program.bodies()[*target].result.ok_or_else(||error("missing call result"))?),
                HostCall(sig)=>Some(sig.result),
                Jump(_)|JumpFalse(_)|Pop|Print|Return|Halt=>None,
                Trap=>return Err(error("reachable trap in verified stack SSA")),
            };
            let result=if let Some(ty)=result_ty{
                let value=define(&mut values,ty,Origin::Instruction{pc})?;
                stack.push(value);Some(value)
            }else{None};
            operations.push(Operation{pc,operands,result,local});
        }
        let mut successors=Vec::new();
        for (edge,pc) in block.successors.iter().copied().enumerate(){
            let Some(pc)=pc else{continue;};
            if edge!=0&&block.successors[0]==Some(pc){continue;}
            charge(work,1)?;
            let target=graph.block_at(pc).ok_or_else(||error("invalid stack SSA successor"))?;
            retain_operands(&mut retained,stack.len(),work)?;
            if let Some(args)=&arguments[target]{
                if args.len()!=stack.len()||args.iter().zip(&stack).any(|(a,b)|values[*a].ty!=values[*b].ty){
                    return Err(error("inconsistent stack SSA edge types"));
                }
            }else{
                charge(work,stack.len())?;
                let mut args=Vec::with_capacity(stack.len());
                for (index,&value) in stack.iter().enumerate(){
                    let ty=values[value].ty;
                    args.push(define(&mut values,ty,Origin::Argument{block:target,index})?);
                }
                arguments[target]=Some(args);pending.push(target);
            }
            successors.push(Edge{target,arguments:stack.clone()});
        }
        // Keep the argument list available until all incoming edges have
        // been seen, including backedges to an already processed block.
        let args=arguments[id].as_ref().ok_or_else(||error("missing stack SSA arguments"))?;
        charge(work,args.len())?;
        blocks[id]=Some(Block{id,arguments:args.clone(),operations,successors});
    }
    charge(work,n)?;
    Ok(StackSsa{locals,values,blocks:blocks.into_iter().flatten().collect()})
}

#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Body,Located,Op,Scalar,Value as Literal,VerifyLimits,HostSignature};
    use std::sync::Arc;
    fn code(ops:Vec<Instruction>)->Vec<Located>{ops.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect()}
    fn check_edges(ssa:&StackSsa){
        for block in &ssa.blocks{
            for edge in &block.successors{
                let target=ssa.blocks.iter().find(|b|b.id==edge.target).unwrap();
                assert_eq!(edge.arguments.len(),target.arguments.len());
                for (i,(&a,&b)) in edge.arguments.iter().zip(&target.arguments).enumerate(){
                    assert_eq!(ssa.values[a].ty,ssa.values[b].ty);
                    assert_eq!(ssa.values[b].origin,Origin::Argument{block:target.id,index:i});
                }
            }
        }
    }
    #[test]fn stack_ssa_materialization_consumes_exact_shared_allowance(){
        use Instruction::*;
        let mut ops=vec![Push(Literal::Int(7)),Jump(2)];
        for _ in 0..128{ops.extend([Push(Literal::Int(1)),Binary(Op::Add)]);}
        ops.extend([Print,Halt]);
        let p=Program::new(code(ops),0,VerifyLimits::default()).unwrap();
        let mut work=MAX_WORK;
        let expected=build_with_remaining(&p,0,&mut work).unwrap();
        let consumed=MAX_WORK-work;
        let mut exact=consumed;
        assert_eq!(build_with_remaining(&p,0,&mut exact).unwrap(),expected);
        assert_eq!(exact,0);
        assert!(build_with_budget(&p,0,consumed-1).is_err());
    }
    #[test]fn diamond_passes_distinct_values_to_same_block_argument(){
        use Instruction::*;
        let p=Program::new(code(vec![Push(Literal::Bool(true)),JumpFalse(4),Push(Literal::Int(1)),Jump(5),
            Push(Literal::Int(2)),Print,Halt,Push(Literal::Int(9)),Print,Halt]),0,VerifyLimits::default()).unwrap();
        let s=build(&p,0).unwrap();
        assert_eq!(s.blocks.len(),4);check_edges(&s);
        let join=&s.blocks[3];assert_eq!(join.arguments.len(),1);
        assert_eq!(join.operations[0].operands,join.arguments);
        let a=s.blocks[1].successors[0].arguments[0];let b=s.blocks[2].successors[0].arguments[0];
        assert_ne!(a,b);
        assert_eq!(s.values[a].origin,Origin::Instruction{pc:2});
        assert_eq!(s.values[b].origin,Origin::Instruction{pc:4});
        assert_eq!(s.values[join.arguments[0]].ty,Type::Int);
        assert_eq!(build(&p,0).unwrap(),s);
        assert!(build_with_budget(&p,0,1).is_err());assert!(build(&p,1).is_err());
    }
    #[test]fn loop_carries_stack_value_through_backedge(){
        use Instruction::*;
        let p=Program::new(code(vec![Push(Literal::Int(0)),Jump(2),Push(Literal::Int(1)),Binary(Op::Add),
            Push(Literal::Bool(false)),JumpFalse(7),Jump(2),Print,Halt]),0,VerifyLimits::default()).unwrap();
        let s=build(&p,0).unwrap();check_edges(&s);
        let loop_block=&s.blocks[1];let add=&loop_block.operations[1];
        assert_eq!(add.operands[0],loop_block.arguments[0]);assert_eq!(s.values[add.result.unwrap()].ty,Type::Int);
        assert_eq!(s.blocks[2].successors[0].target,1);
        assert_eq!(s.blocks[2].successors[0].arguments,s.blocks[2].arguments);
    }
    #[test]fn local_links_calls_and_aggregate_operand_order(){
        use Instruction::*;
        let sig=Arc::new(HostSignature{name:"echo".into(),params:vec![Type::Int],result:Type::Int});
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:1,code:code(vec![
                Push(Literal::Int(4)),Store(0),Load(0),Push(Literal::Int(9)),MakeArray(Scalar::Int,2),
                Push(Literal::Int(0)),Index,Call(1),HostCall(sig),Print,Halt])},
            Body{name:"f".into(),params:vec![Type::Int],result:Some(Type::Int),slots:1,code:code(vec![Load(0),Return])},
        ],VerifyLimits::default()).unwrap();
        let s=build(&p,0).unwrap();let ops=&s.blocks[0].operations;
        assert_eq!(ops[1].local.unwrap().value,ops[2].local.unwrap().value);
        assert_eq!(ops[1].operands,[ops[0].result.unwrap()]);
        assert_eq!(ops[4].operands,[ops[2].result.unwrap(),ops[3].result.unwrap()]);
        assert_eq!(s.values[ops[4].result.unwrap()].ty,Type::Array(Scalar::Int));
        for pc in [6,7,8]{assert_eq!(s.values[ops[pc].result.unwrap()].ty,Type::Int);}
        assert_eq!(ops[7].operands,[ops[6].result.unwrap()]);
        assert_eq!(ops[8].operands,[ops[7].result.unwrap()]);
        let f=build(&p,1).unwrap();
        assert_eq!(f.locals.versions[f.blocks[0].operations[0].local.unwrap().value].origin,local_ssa::Origin::Parameter);
    }
}
