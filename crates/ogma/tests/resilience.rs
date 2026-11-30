//! Deterministic generated regression cases; no random dependency or timing thresholds.
use ogma::{bytecode::{codec,Program,VerifyLimits,Value},vm,Diagnostic};
struct Rng(u64);
impl Rng{
    fn next(&mut self)->u64{
        self.0=self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn pick(&mut self,n:usize)->usize{((self.next()>>32) as usize)%n}
}
fn expression(rng:&mut Rng,depth:usize)->String{
    if depth==0||rng.pick(4)==0{
        return ["0","1","-1","2","-7","9223372036854775807","-9223372036854775808"][rng.pick(7)].into();
    }
    let a=expression(rng,depth-1);
    let b=expression(rng,depth-1);
    match rng.pick(8){
        0=>format!("({a}) + ({b})"),
        1=>format!("({a}) - ({b})"),
        2=>format!("({a}) * ({b})"),
        3=>format!("({a}) / ({b})"),
        4=>format!("({a}) % ({b})"),
        5=>format!("if true {{ {a} }} else {{ {b} }}"),
        6=>format!("if false {{ {a} }} else {{ {b} }}"),
        _=>format!("match 1 {{0 => {a}, _ => {b}}}"),
    }
}
fn outcome(program:&Program)->Result<Vec<Value>,Diagnostic>{
    vm::execute(program,100_000).map(|result|result.output)
}
#[test]
fn generated_programs_preserve_values_faults_and_spans_after_optimization(){
    for seed in 0..256{
        let mut rng=Rng(seed);
        let expr=expression(&mut rng,4);
        let source=format!("fn f()->int = {expr}; print(f());");
        let p=ogma::compile_named("generated.ogm",&source).unwrap_or_else(|e|panic!("seed {seed}: {e}: {source}"));
        let q=ogma::optimizer::optimize_default(&p,VerifyLimits::default()).unwrap();
        let data=codec::encode(&q).unwrap();
        let restored=codec::decode(&data,VerifyLimits::default()).unwrap();
        let expected=outcome(&p);
        let compact=ogma::optimizer::optimize_compact(&p,VerifyLimits::default()).unwrap();
        assert_eq!(outcome(&compact),expected,"compact seed {seed}: {source}");
        let compact_restored=codec::decode(&codec::encode(&compact).unwrap(),VerifyLimits::default()).unwrap();
        assert_eq!(outcome(&compact_restored),expected,"compact codec seed {seed}: {source}");
        assert_eq!(outcome(&q),expected,"seed {seed}: {source}");
        assert_eq!(outcome(&restored),expected,"seed {seed}: {source}");
        assert_eq!(codec::encode(&restored).unwrap(),data);
        assert_eq!(codec::encode(&ogma::compile_named("generated.ogm",&source).unwrap()).unwrap(),codec::encode(&p).unwrap());
    }
}
#[test]
fn generated_branch_and_loop_programs_preserve_values_and_faults_across_sparse_passes(){
    use ogma::optimizer::{self,SsaConstants,SsaConditionalConstants,ConstantFold,ControlFlowSimplify};
    for seed in 0..128{
        let mut rng=Rng(seed);
        let expr=expression(&mut rng,3);
        let other=expression(&mut rng,2);
        // A local phi, a loop-carried induction value, and an infeasible
        // branch all participate. Arithmetic faults in reachable arms must
        // retain their original diagnostic and must not be optimized away.
        let condition=if seed%2==0{"true"}else{"false"};
        let source=format!("fn f()->int {{ let mut value=0; if {condition} {{ value={expr}; }} else {{ value={other}; }} for i in 0..3 {{ value=value+i; }} return value; }} print(f());");
        let p=ogma::compile_named("generated-flow.ogm",&source).unwrap_or_else(|e|panic!("seed {seed}: {e}: {source}"));
        let expected=outcome(&p);
        let limits=VerifyLimits::default();
        let compact=optimizer::optimize_compact(&p,limits).unwrap();
        assert_eq!(outcome(&compact),expected,"compact flow seed {seed}: {source}");
        assert_eq!(outcome(&codec::decode(&codec::encode(&compact).unwrap(),limits).unwrap()),expected);
        for passes in [
            [&SsaConstants as &dyn optimizer::Pass,&ConstantFold,&ControlFlowSimplify],
            [&SsaConditionalConstants as &dyn optimizer::Pass,&ConstantFold,&ControlFlowSimplify],
        ]{
            let q=optimizer::optimize(&p,&passes,limits).unwrap();
            assert_eq!(outcome(&q),expected,"seed {seed}: {source}");
            let restored=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
            assert_eq!(outcome(&restored),expected,"seed {seed}: {source}");
        }
    }
}
fn inspect_artifact(bytes:&[u8]){
    let limits=VerifyLimits{instructions:512,slots:128,stack:128};
    if let Ok(p)=codec::decode(bytes,limits){
        let canonical=codec::encode(&p).unwrap();
        let q=codec::decode(&canonical,limits).unwrap();
        assert_eq!(codec::encode(&q).unwrap(),canonical);
        // A valid but adversarial program may loop or fail. It must not panic.
        let limits=vm::Limits{fuel:1024,slots:128,stack:128,call_depth:8,output_values:32,work:16384,..vm::Limits::default()};
        let _=vm::execute_with_limits(&p,limits);
    }
}
#[test]
fn malformed_artifacts_are_bounded_and_successful_decodes_roundtrip(){
    let source="fn f(n:int)->int = if n>0 { n+1 } else {0}; print(f(2)); print([\"é\",\"x\"]);";
    let p=ogma::compile_named("fuzz.ogm",source).unwrap();
    let data=codec::encode(&p).unwrap();
    for n in 0..data.len(){assert!(codec::decode(&data[..n],VerifyLimits::default()).is_err());}
    for i in 0..data.len(){
        for mask in [1,0x80,0xff]{
            let mut mutated=data.clone();mutated[i]^=mask;
            inspect_artifact(&mutated);
        }
    }
    let mut rng=Rng(0x8913a5);
    for _ in 0..512{
        let mut bytes=vec![0;rng.pick(128)];
        for b in &mut bytes{*b=rng.next() as u8;}
        inspect_artifact(&bytes);
    }
}
#[test]
fn malformed_source_never_panics_and_diagnostics_stay_in_bounds(){
    let atoms=["let","fn","match","{","}","(",")","[","]",";","=>","-","/","9223372036854775808","é","\"","'","\\","\n","#","abc","0","true"," "];
    let mut rng=Rng(0x2d0c);
    for seed in 0..1024{
        let mut source=String::new();
        for _ in 0..(1+rng.pick(32)){
            source.push_str(atoms[rng.pick(atoms.len())]);
            if rng.pick(2)==0{source.push(' ');}
        }
        match ogma::compile_named("fuzz.ogm",&source){
            Ok(p)=>inspect_artifact(&codec::encode(&p).unwrap()),
            Err(e)=>{
                assert!(e.span.start<=e.span.end&&e.span.end<=source.len(),"seed {seed}: {source:?}: {e}");
                assert!(source.is_char_boundary(e.span.start)&&source.is_char_boundary(e.span.end),"seed {seed}: {source:?}: {e}");
            }
        }
    }
}
