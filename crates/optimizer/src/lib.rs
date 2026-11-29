//! Pluggable verified-bytecode optimization passes.
use veyra_bytecode::{eval,Body,Instruction,Located,Program,VerifyLimits};
use veyra_diagnostics::Diagnostic;
pub trait Pass {
    fn name(&self)->&str;
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>;
}
pub fn optimize(program:&Program,passes:&[&dyn Pass],limits:VerifyLimits)->Result<Program,Diagnostic>{
    let mut current=program.clone();
    for pass in passes{current=pass.transform(&current,limits)?;}
    // Also enforce the requested limits for an empty pipeline.
    Program::module(current.bodies().to_vec(),limits)
}
#[derive(Default)]
pub struct ConstantFold;
impl Pass for ConstantFold{
    fn name(&self)->&str{"constant-fold"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let bodies=program.bodies().iter().map(fold_body).collect::<Result<Vec<_>,_>>()?;
        Program::module(bodies,limits)
    }
}
fn fold_body(body:&Body)->Result<Body,Diagnostic>{
    use Instruction::*;
    let code=&body.code;
    let graph=veyra_bytecode::cfg::Graph::build(code)?;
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
                    (Push(a),Push(b)) if !matches!((&a,&b),(veyra_bytecode::Value::String(_),_)|(_,veyra_bytecode::Value::String(_)))=>eval::binary(op,a,b).ok().map(|v|(2,v)),_=>None
                }
            },
            _=>None,
        };
        if let Some((remove,value))=candidate{
            output.truncate(output.len()-remove);
            output.push(Located{instruction:Push(value),span:loc.span});
        }else{output.push(loc.clone());}
    }
    for loc in &mut output{
        loc.instruction=match loc.instruction.clone(){Jump(t)=>Jump(remap[t]),JumpFalse(t)=>JumpFalse(remap[t]),other=>other};
    }
    Ok(Body{name:body.name.clone(),params:body.params.clone(),result:body.result,slots:body.slots,code:output})
}

#[derive(Default)]
pub struct ControlFlowSimplify;
impl Pass for ControlFlowSimplify{
    fn name(&self)->&str{"control-flow-simplify"}
    fn transform(&self,program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
        let bodies=program.bodies().iter().map(simplify).collect::<Result<Vec<_>,_>>()?;
        Program::module(bodies,limits)
    }
}
fn simplify(body:&Body)->Result<Body,Diagnostic>{
    use Instruction::*;
    use veyra_bytecode::{cfg::Graph,Value};
    let mut code=body.code.clone();
    let graph=Graph::build(&code)?;
    for block in graph.blocks(){
        if block.end-block.start<2{continue;}
        let i=block.end-2;
        if let (Push(Value::Bool(value)),JumpFalse(target))=(&code[i].instruction,&code[i+1].instruction){
            let next=if *value{block.end}else{*target};
            if next<code.len(){code[i].instruction=Jump(next);}
        }
    }
    let graph=Graph::build(&code)?;
    let reachable=graph.reachable()?;
    let mut output=Vec::new();let mut remap=vec![usize::MAX;code.len()];
    for (id,block) in graph.blocks().iter().enumerate(){
        if !reachable[id]{continue;}
        for i in block.start..block.end{remap[i]=output.len();output.push(code[i].clone());}
    }
    for loc in &mut output{
        match &mut loc.instruction{
            Jump(target)|JumpFalse(target)=>{*target=remap[*target];}
            _=>{}
        }
    }
    Ok(Body{code:output,..body.clone()})
}
/// Single default pipeline shared by library and CLI.
pub fn optimize_default(program:&Program,limits:VerifyLimits)->Result<Program,Diagnostic>{
    optimize(program,&[&ConstantFold,&ControlFlowSimplify],limits)
}
