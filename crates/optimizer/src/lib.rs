//! Pluggable verified-bytecode optimization passes.
use ogma_bytecode::{eval,Body,Instruction,Located,Program,VerifyLimits};
use ogma_diagnostics::Diagnostic;
mod propagation;
pub use propagation::ConstantPropagation;
mod liveness;
pub use liveness::{DeadStores,SlotPacking};
mod discard;
pub use discard::DiscardPure;
pub mod local_ssa;
pub mod stack_ssa;
mod ssa_constants;
pub use ssa_constants::{SsaConstants,SsaConditionalConstants};
pub trait Pass {
    fn name(&self)->&str;
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>;
}
fn verify_like(bodies:Vec<Body>,limits:VerifyLimits,original:&Program)->Result<Program,Diagnostic>{
    let verified=Program::module(bodies,limits)?;
    match original.source_map(){Some(map)=>verified.with_source_map(map.clone()),None=>Ok(verified)}
}
pub fn optimize(program:&Program,passes:&[&dyn Pass],limits:VerifyLimits)->Result<Program,Diagnostic>{
    // A Pass can choose different limits, but cannot create an unverified
    // Program. Check its recorded verification facts rather than re-running
    // dataflow or cloning every instruction at each pipeline boundary.
    if passes.is_empty(){program.check_limits(limits)?;return Ok(program.clone());}
    let mut current=program.clone();
    for pass in passes{
        let mut transformed=pass.transform(&current,limits)?;
        transformed.check_limits(limits)?;
        if let Some(map)=current.source_map(){transformed=transformed.with_source_map(map.clone())?;}
        current=transformed;
    }
    Ok(current)
}
#[derive(Default)]
pub struct ConstantFold;
impl Pass for ConstantFold{
    fn name(&self)->&str{"constant-fold"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let mut work=propagation::MAX_WORK;
        let changes=program.bodies().iter().map(|body|{
            let replacements=propagation::replacements(body,program.bodies(),&mut work).unwrap_or_default();
            // Propagation's optional materialization shares its analysis
            // allowance. Plain literal folding has its own existing path.
            if replacements.is_empty()||propagation::charge(&mut work,body.code.len()).is_none(){return fold_body(body);}
            let mut changed=body.clone();
            for (pc,value) in replacements{changed.code[pc].instruction=Instruction::Push(value.value());}
            Ok(Some(fold_body(&changed)?.unwrap_or(changed)))
        }).collect::<Result<Vec<_>,Diagnostic>>()?;
        if changes.iter().all(Option::is_none){program.check_limits(limits)?;return Ok(program.clone());}
        let bodies=changes.into_iter().zip(program.bodies()).map(|(new,old)|new.unwrap_or_else(||old.clone())).collect();
        verify_like(bodies,limits,program)
    }
}
fn fold_body(body:&Body)->Result<Option<Body>,Diagnostic>{
    use Instruction::*;
    let code=&body.code;
    // Without a first adjacent literal candidate, no cascade can begin.
    // Avoid allocating graph, remap or output buffers for straight-line
    // loads, calls, prints and other nonfoldable instruction sequences.
    let unary=code.windows(2).any(|p|matches!((&p[0].instruction,&p[1].instruction),(Push(_),Unary(_)|Promote)));
    let binary=code.windows(3).any(|p|matches!((&p[0].instruction,&p[1].instruction,&p[2].instruction),(Push(a),Push(b),Binary(_))
        if !matches!((a,b),(ogma_bytecode::Value::String(_),_)|(_,ogma_bytecode::Value::String(_)))));
    if !unary&&!binary{return Ok(None);}
    let graph=ogma_bytecode::cfg::Graph::build(code)?;
    let mut leaders=vec![false;code.len()];
    for block in graph.blocks(){leaders[block.start]=true;}
    let mut remap=vec![0usize;code.len()];
    let mut output:Vec<Located>=Vec::with_capacity(code.len());
    let mut block_start=0;
    for (i,loc) in code.iter().enumerate(){
        if leaders[i]{block_start=output.len();remap[i]=block_start;}
        let available=output.len()-block_start;
        let candidate=match loc.instruction.clone(){
            Unary(op) if available>=1=>match output.last().unwrap().instruction.clone(){Push(v)=>eval::unary(op,v).ok().map(|v|(1,v)),_=>None},
            Promote if available>=1=>match output.last().unwrap().instruction.clone(){Push(v)=>eval::promote(v).ok().map(|v|(1,v)),_=>None},
            Binary(op) if available>=2=>{
                match (output[output.len()-2].instruction.clone(),output[output.len()-1].instruction.clone()){
                    (Push(a),Push(b)) if !matches!((&a,&b),(ogma_bytecode::Value::String(_),_)|(_,ogma_bytecode::Value::String(_)))=>eval::binary(op,a,b).ok().map(|v|(2,v)),_=>None
                }
            },
            _=>None,
        };
        if let Some((remove,value))=candidate{
            output.truncate(output.len()-remove);
            output.push(Located{instruction:Push(value),span:loc.span});
        }else{output.push(loc.clone());}
    }
    if output.len()==code.len(){return Ok(None);}
    for loc in &mut output{
        if let Jump(t)|JumpFalse(t)=&mut loc.instruction{*t=remap[*t];}
    }
    Ok(Some(Body{name:body.name.clone(),params:body.params.clone(),result:body.result,slots:body.slots,code:output}))
}

#[derive(Default)]
pub struct ControlFlowSimplify;
impl Pass for ControlFlowSimplify{
    fn name(&self)->&str{"control-flow-simplify"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let changes=program.bodies().iter().map(simplify).collect::<Result<Vec<_>,_>>()?;
        if changes.iter().all(Option::is_none){program.check_limits(limits)?;return Ok(program.clone());}
        let bodies=changes.into_iter().zip(program.bodies()).map(|(new,old)|new.unwrap_or_else(||old.clone())).collect();
        verify_like(bodies,limits,program)
    }
}
/// Resolve acyclic chains of unconditional jumps in linear time. Cycles
/// and paths into cycles deliberately keep their original targets, so
/// nonterminating control flow is not turned into fallthrough or a return.
fn thread_jumps(code:&mut [Located])->bool{
    use Instruction::*;
    #[derive(Clone,Copy)]
    enum Target{Unknown,Visiting,Resolved(usize),Cyclic}
    let mut targets=vec![Target::Unknown;code.len()];
    let mut path=Vec::new();
    for start in 0..code.len(){
        if !matches!(targets[start],Target::Unknown){continue;}
        let mut current=start;
        let result=loop{
            match targets[current]{
                Target::Resolved(target)=>break Target::Resolved(target),
                Target::Visiting|Target::Cyclic=>break Target::Cyclic,
                Target::Unknown=>{
                    targets[current]=Target::Visiting;path.push(current);
                    if let Jump(next)=code[current].instruction{current=next;}
                    else{break Target::Resolved(current);}
                }
            }
        };
        for pc in path.drain(..){targets[pc]=result;}
    }
    let mut changed=false;
    for loc in code{
        if let Jump(t)|JumpFalse(t)=&mut loc.instruction{
            if let Target::Resolved(target)=targets[*t]{
                changed|=*t!=target;
                *t=target;
            }
        }
    }
    changed
}
fn simplify(body:&Body)->Result<Option<Body>,Diagnostic>{
    use Instruction::*;
    use ogma_bytecode::{cfg::Graph,Value};
    // Verified straight-line bodies have a single terminal instruction.
    // A prior terminator can leave dead code, so it must still be analyzed.
    let code=&body.code;
    if !code.iter().enumerate().any(|(i,loc)|match loc.instruction{
        Jump(_)|JumpFalse(_)=>true,
        Halt|Return|Trap=>i+1<code.len(),
        _=>false,
    }){return Ok(None);}
    let mut code=code.clone();
    let mut changed=false;
    let graph=Graph::build(&code)?;
    for block in graph.blocks(){
        if block.end-block.start<2{continue;}
        let i=block.end-2;
        if let (Push(Value::Bool(value)),JumpFalse(target))=(&code[i].instruction,&code[i+1].instruction){
            let next=if *value{block.end}else{*target};
            if next<code.len(){code[i].instruction=Jump(next);changed=true;}
        }
    }
    changed|=thread_jumps(&mut code);
    let graph=Graph::build(&code)?;
    let reachable=graph.reachable()?;
    if !changed&&reachable.iter().all(|r|*r){return Ok(None);}
    let mut output=Vec::new();let mut remap=vec![usize::MAX;code.len()];
    for (id,block) in graph.blocks().iter().enumerate(){
        if !reachable[id]{continue;}
        for (i,loc) in code.iter().enumerate().take(block.end).skip(block.start){
            remap[i]=output.len();output.push(loc.clone());
        }
    }
    for loc in &mut output{
        match &mut loc.instruction{
            Jump(target)|JumpFalse(target)=>{*target=remap[*target];}
            _=>{}
        }
    }
    Ok(Some(Body{name:body.name.clone(),params:body.params.clone(),result:body.result,slots:body.slots,code:output}))
}
/// Opt-in compact pipeline. Unlike the default pipeline this also changes
/// physical local-slot requirements and removes discarded pure operations.
pub fn optimize_compact(program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
    // Built-in compact passes never increase the input's verified resource
    // bounds. Permit intermediates up to those bounds, then enforce the
    // caller's requested final limits. The generic optimize API deliberately
    // retains its stricter per-pass contract for arbitrary third-party passes.
    let intermediate=VerifyLimits{
        instructions:program.instruction_count().max(limits.instructions),
        slots:program.max_slots().max(limits.slots),
        stack:program.max_stack().max(limits.stack),
    };
    let result=optimize(program,&[&ConstantFold,&ControlFlowSimplify,&DeadStores,&DiscardPure,&SlotPacking],intermediate)?;
    result.check_limits(limits)?;
    Ok(result)
}
/// Single default pipeline shared by library and CLI.
pub fn optimize_default(program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
    optimize(program,&[&ConstantFold,&ControlFlowSimplify],limits)
}


#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::Value;
    use ogma_diagnostics::Span;
    fn program(count:usize)->Program{
        let span=Span{start:0,end:0};
        let mut code=Vec::new();
        for _ in 0..count{
            code.push(Located{instruction:Instruction::Push(Value::Int(1)),span});
            code.push(Located{instruction:Instruction::Pop,span});
        }
        code.push(Located{instruction:Instruction::Halt,span});
        Program::new(code,0,VerifyLimits::default()).unwrap()
    }
    struct Expand;
    impl Pass for Expand{
        fn name(&self)->&str{"expand"}
        fn transform(&self,_:&Program,_:VerifyLimits)->Result<Program,Diagnostic>{Ok(program(4))}
    }
    struct Observe<'a>(&'a std::cell::Cell<bool>);
    impl Pass for Observe<'_>{
        fn name(&self)->&str{"observe"}
        fn transform(&self,p:&Program,_:VerifyLimits)->Result<Program,Diagnostic>{self.0.set(true);Ok(p.clone())}
    }
    #[test]fn invalid_intermediate_never_reaches_next_pass(){
        let seen=std::cell::Cell::new(false);
        let limits=VerifyLimits{instructions:3,..VerifyLimits::default()};
        assert!(optimize(&program(1),&[&Expand,&Observe(&seen)],limits).is_err());
        assert!(!seen.get());
        assert!(optimize(&program(4),&[],limits).is_err());
        let original=program(1);
        let verified=optimize(&original,&[],limits).unwrap();
        assert!(std::ptr::eq(original.bodies(),verified.bodies()));
    }
    #[test]fn unchanged_default_passes_share_the_verified_program(){
        use Instruction::*;
        use ogma_bytecode::Op;
        let span=Span{start:0,end:0};
        let limits=VerifyLimits::default();
        for code in [
            vec![Push(Value::Int(1)),Print,Halt],
            vec![Push(Value::Int(1)),Push(Value::Int(0)),Binary(Op::Div),Print,Halt],
            vec![Jump(0)],
        ]{
            let original=Program::new(code.into_iter().map(|instruction|Located{instruction,span}).collect(),0,limits).unwrap();
            let folded=optimize(&original,&[&ConstantFold],limits).unwrap();
            let simplified=optimize_default(&original,limits).unwrap();
            assert!(std::ptr::eq(original.bodies(),folded.bodies()));
            assert!(std::ptr::eq(original.bodies(),simplified.bodies()));
            assert_eq!(ogma_bytecode::codec::encode(&original).unwrap(),ogma_bytecode::codec::encode(&simplified).unwrap());
        }
        let original=Program::new(vec![Push(Value::Int(1)),Push(Value::Int(2)),Binary(Op::Add),Print,Halt]
            .into_iter().map(|instruction|Located{instruction,span}).collect(),0,limits).unwrap();
        let folded=optimize_default(&original,limits).unwrap();
        assert!(!std::ptr::eq(original.bodies(),folded.bodies()));
        assert_eq!(folded.instruction_count(),3);
        assert!(optimize_default(&folded,VerifyLimits{instructions:2,..limits}).is_err());
    }
    #[test]fn jump_threading_handles_long_chains_and_cycles_without_recursion(){
        use Instruction::*;
        let span=Span{start:0,end:0};
        let loc=|instruction|Located{instruction,span};
        let limits=VerifyLimits::default();
        let mut code:Vec<_>=(1..50_000).map(|i|loc(Jump(i))).collect();
        code.push(loc(Push(Value::Int(42))));code.push(loc(Print));code.push(loc(Halt));
        let p=Program::new(code,0,limits).unwrap();
        let q=optimize(&p,&[&ControlFlowSimplify],limits).unwrap();
        assert_eq!(q.instruction_count(),4);
        assert!(matches!(q.instructions()[0].instruction,Jump(1)));
        assert!(matches!(q.instructions()[1].instruction,Push(Value::Int(42))));
        let p=Program::new(vec![loc(Jump(1)),loc(Jump(2)),loc(Jump(1))],0,limits).unwrap();
        let q=optimize(&p,&[&ControlFlowSimplify],limits).unwrap();
        assert_eq!(q.instruction_count(),3);
        for (i,t) in [1,2,1].into_iter().enumerate(){assert!(matches!(q.instructions()[i].instruction,Jump(x) if x==t));}
        let p=Program::new(vec![loc(Jump(0))],0,limits).unwrap();
        assert_eq!(optimize_default(&p,limits).unwrap().instruction_count(),1);
    }
    #[test]fn compact_pipeline_checks_final_limits_after_all_reductions(){
        use Instruction::*;
        let span=Span{start:0,end:0};
        let p=Program::new(vec![
            Push(Value::Int(7)),Store(0),Load(0),Print,
            Push(Value::Int(9)),Store(1),Load(1),Print,Halt,
        ].into_iter().map(|instruction|Located{instruction,span}).collect(),2,VerifyLimits::default()).unwrap();
        let limits=VerifyLimits{instructions:5,slots:0,stack:1};
        let q=optimize_compact(&p,limits).unwrap();
        assert_eq!((q.instruction_count(),q.slot_count(),q.max_stack()),(5,0,1));
        assert!(optimize_compact(&p,VerifyLimits{instructions:4,..limits}).is_err());
        assert!(optimize_compact(&p,VerifyLimits{stack:0,..limits}).is_err());
        assert!(optimize(&p,&[&ConstantFold,&DeadStores],limits).is_err());
    }
    #[test]fn a_transform_can_reduce_input_to_tighter_limits(){
        use ogma_bytecode::Op;
        let span=Span{start:0,end:0};
        let p=Program::new(vec![
            Instruction::Push(Value::Int(1)),Instruction::Push(Value::Int(2)),
            Instruction::Binary(Op::Add),Instruction::Pop,Instruction::Halt,
        ].into_iter().map(|instruction|Located{instruction,span}).collect(),0,VerifyLimits::default()).unwrap();
        let reduced=optimize(&p,&[&ConstantFold],VerifyLimits{instructions:3,slots:0,stack:1}).unwrap();
        assert_eq!(reduced.instruction_count(),3);
        assert_eq!(reduced.max_stack(),1);
    }
}
