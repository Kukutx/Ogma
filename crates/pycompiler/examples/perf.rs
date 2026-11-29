//! Dependency-free reproducible workload. Timing is informational, not a CI threshold.
use std::{hint::black_box,time::Instant};
use pycompiler::{compile,compile_optimized,vm,parser::Value};
fn main(){
    let source="fn step(n: int) -> int {if false {return 1/0;} return n+(2*3-5);} let i=0;while i<10000 {i=step(i);} print(i);";
    for (name,p) in [("plain",compile(source).unwrap()),("optimized",compile_optimized(source).unwrap())]{
        let start=Instant::now();let mut steps=0;
        for _ in 0..20{
            let result=black_box(vm::execute(black_box(&p),1_000_000).unwrap());
            assert_eq!(result.output,vec![Value::Int(10000)]);steps+=result.steps;
        }
        println!("workload={name} iterations=20 steps={steps} elapsed_ns={} bytecode_bytes={}",start.elapsed().as_nanos(),pycompiler::bytecode::codec::encode(&p).unwrap().len());
    }
}
