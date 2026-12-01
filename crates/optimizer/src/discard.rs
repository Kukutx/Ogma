//! Remove purely discarded values without suppressing fallible computation.
use crate::{Pass,verify_like};
use ogma_bytecode::{cfg::Graph,Body,Instruction,Program,VerifyLimits};
use ogma_diagnostics::Diagnostic;
const MAX_WORK:usize=16*1024*1024;
fn charge(work:&mut usize,n:usize)->Option<()>{*work=work.checked_sub(n)?;Some(())}
fn compact(body:&Body,work:&mut usize)->Option<Body>{
    use Instruction::*;
    let code=&body.code;
    // A body without any possible discard candidate needs no CFG or
    // rewrite tables. Admit the entire linear candidate scan first.
    charge(work,code.len())?;
    if !code.iter().enumerate().any(|(i,loc)|{
        matches!(loc.instruction,Jump(target) if target==i+1)||
            (i+2<code.len()&&matches!(loc.instruction,Push(_)|Load(_))&&matches!(code[i+1].instruction,Pop))
    }){return None;}
    let graph=Graph::build_with_remaining(code,work).ok()?;
    charge(work,code.len().checked_mul(3)?)?;
    let mut keep=vec![true;code.len()];
    for block in graph.blocks(){
        let mut i=block.start;
        while i<block.end{
            // A pair must be inside one basic block: a branch cannot target
            // the Pop alone. Keep a last pair if no instruction follows it
            // in the body (possible in unreachable, unterminated blocks).
            if i+1<block.end&&i+2<code.len()&&
                matches!(code[i].instruction,Push(_)|Load(_))&&matches!(code[i+1].instruction,Pop){
                keep[i]=false;keep[i+1]=false;i+=2;continue;
            }
            // No stack effect and same next PC. A self-loop is not removed.
            if matches!(code[i].instruction,Jump(target) if target==i+1){keep[i]=false;}
            i+=1;
        }
    }
    if keep.iter().all(|k|*k){return None;}
    // The final instruction is retained; eliminated targets always forward
    // to the next surviving instruction, even across whole empty blocks.
    // Remap construction, backward forwarding and output traversal
    // all scale with the original code length, not only surviving code.
    charge(work,code.len().checked_mul(3)?)?;
    let mut remap=vec![0;code.len()];
    let mut next=0;
    for (i,present) in keep.iter().enumerate(){if *present{remap[i]=next;next+=1;}}
    for i in (0..code.len()).rev(){if !keep[i]{remap[i]=remap[i+1];}}
    charge(work,next)?;
    let mut output=Vec::new();
    output.try_reserve_exact(next).ok()?;
    for (i,loc) in code.iter().enumerate(){
        if !keep[i]{continue;}
        let mut loc=loc.clone();
        if let Jump(t)|JumpFalse(t)=&mut loc.instruction{*t=remap[*t];}
        output.push(loc);
    }
    Some(Body{name:body.name.clone(),params:body.params.clone(),result:body.result,slots:body.slots,code:output})
}
/// Opt-in: exact fuel/stack/work metrics may change. No fallible unary or
/// binary operation, call, array construction or output is removed.
#[derive(Default)]
pub struct DiscardPure;
impl Pass for DiscardPure{
    fn name(&self)->&str{"discard-pure"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        transform_with_budget(program,limits,MAX_WORK)
    }
}
fn transform_with_budget(program:&Program,limits:VerifyLimits,mut work:usize)->Result<Program,Diagnostic>{
    if charge(&mut work,program.bodies().len()).is_none(){
        program.check_limits(limits)?;return Ok(program.clone());
    }
    let changes:Vec<_>=program.bodies().iter().map(|body|compact(body,&mut work)).collect();
    if changes.iter().all(Option::is_none){program.check_limits(limits)?;return Ok(program.clone());}
    let unchanged=changes.iter().zip(program.bodies()).filter(|(new,_)|new.is_none())
        .try_fold(0usize,|sum,(_,old)|sum.checked_add(old.code.len()));
    if unchanged.and_then(|n|charge(&mut work,n)).is_none(){
        program.check_limits(limits)?;return Ok(program.clone());
    }
    let bodies=changes.into_iter().zip(program.bodies()).map(|(new,old)|new.unwrap_or_else(||old.clone())).collect();
    verify_like(bodies,limits,program)
}
#[cfg(test)]
mod budget_tests{
    use super::*;
    use ogma_bytecode::{Located,Value,Type};
    use ogma_diagnostics::Span;
    #[test]fn discard_candidates_and_complete_output_share_allowance(){
        use Instruction::*;
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let p=Program::module(vec![
            Body{name:"entry".into(),params:vec![],result:None,slots:0,code:vec![loc(Push(Value::Int(7))),loc(Pop),loc(Halt)]},
            Body{name:"unchanged".into(),params:vec![],result:Some(Type::Int),slots:0,code:vec![loc(Push(Value::Int(9))),loc(Return)]},
        ],limits).unwrap();
        let mut work=2;
        assert!(compact(&p.bodies()[1],&mut work).is_none());assert_eq!(work,0);
        let mut work=MAX_WORK;
        assert_eq!(compact(&p.bodies()[0],&mut work).unwrap().code.len(),1);
        let exact=MAX_WORK-work+2+2+2;
        let short=transform_with_budget(&p,limits,exact-1).unwrap();
        assert!(std::ptr::eq(p.bodies(),short.bodies()));
        let full=transform_with_budget(&p,limits,exact).unwrap();
        assert_eq!(full.instruction_count(),3);
        assert!(matches!(full.instructions()[0].instruction,Halt));
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_bytecode::{Located,Value};
    use ogma_diagnostics::Span;
    #[test]fn removed_branch_targets_redirect_to_surviving_instruction(){
        use Instruction::*;
        let loc=|instruction|Located{instruction,span:Span{start:0,end:0}};
        let limits=VerifyLimits::default();
        let p=Program::new(vec![Push(Value::Bool(false)),JumpFalse(4),Push(Value::Int(1)),Pop,
            Push(Value::Int(2)),Pop,Jump(7),Push(Value::Int(42)),Print,Halt].into_iter().map(loc).collect(),0,limits).unwrap();
        let q=DiscardPure.transform(&p,limits).unwrap();
        assert_eq!(q.instruction_count(),5);
        assert!(matches!(q.instructions()[1].instruction,JumpFalse(2)));
        assert!(matches!(q.instructions()[2].instruction,Push(Value::Int(42))));
        // Branch target at Pop means the pair crosses a block boundary:
        // the first Push may not be removed.
        let p=Program::new(vec![Push(Value::Int(1)),Jump(3),Push(Value::Int(2)),Pop,Halt].into_iter().map(loc).collect(),0,limits).unwrap();
        let q=DiscardPure.transform(&p,limits).unwrap();
        assert_eq!(q.instruction_count(),5);
        let p=Program::new(vec![Jump(0),Push(Value::Int(1)),Pop].into_iter().map(loc).collect(),0,limits).unwrap();
        assert_eq!(DiscardPure.transform(&p,limits).unwrap().instruction_count(),3);
    }
}
