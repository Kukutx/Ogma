//! Pluggable verified-bytecode optimization passes.
use pyc_bytecode::{eval,Body,Instruction,Located,Program,VerifyLimits};
use pyc_diagnostics::Diagnostic;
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
        let bodies=program.bodies().iter().map(fold_body).collect();
        Program::module(bodies,limits)
    }
}
fn fold_body(body:&Body)->Body{
    use Instruction::*;
    let code=&body.code;
    let mut leaders=vec![false;code.len()];
    leaders[0]=true;
    for (i,loc) in code.iter().enumerate(){
        match loc.instruction.clone(){
            Jump(target)|JumpFalse(target)=>{leaders[target]=true;if i+1<code.len(){leaders[i+1]=true;}},
            Halt|Return|Trap=>{if i+1<code.len(){leaders[i+1]=true;}},
            _=>{}
        }
    }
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
                    (Push(a),Push(b)) if !matches!((&a,&b),(pyc_bytecode::Value::String(_),_)|(_,pyc_bytecode::Value::String(_)))=>eval::binary(op,a,b).ok().map(|v|(2,v)),_=>None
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
    Body{name:body.name.clone(),params:body.params.clone(),result:body.result,slots:body.slots,code:output}
}
