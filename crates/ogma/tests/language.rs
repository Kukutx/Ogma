use ogma::{compile, run, parser::Value};
#[test]
fn block_bindings_and_numeric_promotion() {
    let result = run("{let x = 1; let y = 3.14; let c: float = x + y; let d = x + y + c; print(d);}", 1000).unwrap();
    let Value::Float(v) = result.output[0] else { panic!("expected float") };
    assert!((v - 8.28).abs() < 1e-10);
}
#[test]
fn precedence_scopes_and_loops() {
    let result = run("let mut x = 2 + 3 * 4; {let x = 'é'; print(x);} while x > 10 {x = x - 1;} if x == 10 {print(x);} else {print(0);}", 1000).unwrap();
    assert_eq!(result.output, vec![Value::Char('é'), Value::Int(10)]);
}
#[test]
fn short_circuit() {
    let result = run("print(false && (1 / 0 == 0)); print(true || (1 / 0 == 0));", 100).unwrap();
    assert_eq!(result.output, vec![Value::Bool(false), Value::Bool(true)]);
}
#[test]
fn rejects_bad_sources() {
    for s in ["let mut x: int; x = true;", "print(unknown);", "let x;", "let x: int; let x: int;", "if 1 {print(0);}", "let x: int; @", "{let x: int;", "print(1.);"] {
        assert!(compile(s).is_err(), "{s}");
    }
}
#[test]
fn checked_runtime_and_fuel() {
    assert!(run("print(1 / 0);", 100).unwrap_err().message.contains("zero"));
    assert!(run("print(9223372036854775807 + 1);", 100).unwrap_err().message.contains("overflow"));
    assert!(run("while true {}", 20).unwrap_err().message.contains("budget"));
}

#[test]
fn bounded_output_and_memory() {
    let program = compile("while true {print(1);}").unwrap();
    let err = ogma::vm::execute_with_limits(&program, ogma::vm::Limits { output_values: 2, ..Default::default() }).unwrap_err();
    assert!(err.message.contains("output limit"));
    let p = compile("let x = 1; print(x);").unwrap();
    assert!(ogma::vm::execute_with_limits(&p, ogma::vm::Limits { slots: 0, ..Default::default() }).is_err());
}

#[test]
fn recursion_and_forward_calls() {
    let s="print(fact(6)); fn fact(n: int) -> int { if n <= 1 {return 1;} return n * fact(n-1); }";
    assert_eq!(run(s,1000).unwrap().output,vec![Value::Int(720)]);
    let s="fn even(n: int) -> bool {if n == 0 {return true;} return odd(n-1);} fn odd(n: int) -> bool {if n == 0 {return false;} return even(n-1);} print(even(12));";
    assert_eq!(run(s,1000).unwrap().output,vec![Value::Bool(true)]);
}
#[test]
fn functions_reject_invalid_contracts() {
    for s in ["fn f() -> int {}", "fn f() -> int {return true;}", "fn f(x: int,x: int) -> int {return x;}", "return 1;", "fn f(x: int) -> int {return x;} print(f());", "{fn f() -> int {return 1;}}"] { assert!(compile(s).is_err(),"{s}"); }
    let p=compile("fn looped() -> int {return looped();} print(looped());").unwrap();
    let e=ogma::vm::execute_with_limits(&p,ogma::vm::Limits{call_depth:4,..Default::default()}).unwrap_err();
    assert!(e.message.contains("call depth"));
}

#[test]
fn portable_module_roundtrip_and_malformed_input(){
    use ogma::bytecode::{codec,VerifyLimits};
    let p=compile("fn f(n: int) -> int {if n == 0 {return 1;} return n*f(n-1);} print(f(5));").unwrap();
    let bytes=codec::encode(&p).unwrap();
    let decoded=codec::decode(&bytes,VerifyLimits::default()).unwrap();
    assert_eq!(codec::encode(&decoded).unwrap(),bytes);
    assert_eq!(ogma::vm::execute(&decoded,1000).unwrap().output,vec![Value::Int(120)]);
    for n in 0..bytes.len(){assert!(codec::decode(&bytes[..n],VerifyLimits::default()).is_err(),"truncation at {n}");}
    let mut bad=bytes.clone();bad[5]=255;assert!(codec::decode(&bad,VerifyLimits::default()).is_err());
    let mut bad=bytes.clone();bad.push(0);assert!(codec::decode(&bad,VerifyLimits::default()).is_err());
    assert!(codec::decode(&bytes,VerifyLimits{instructions:1,..Default::default()}).is_err());
}

#[test]
fn optimization_preserves_results_and_faults(){
    let source="fn calc(n: int) -> int {let mut n = n; while n > 0 {n = n - (1+0);} if n == 0 {return (2+3)*(4+5);} return 0;} print(calc(3)); print(!(true)); print(1+2.5);";
    let plain=compile(source).unwrap();let opt=ogma::compile_optimized(source).unwrap();
    let a=ogma::vm::execute(&plain,1000).unwrap();
    let b=ogma::vm::execute(&opt,1000).unwrap();
    assert_eq!(a.output,b.output);assert!(b.steps<a.steps);
    let count=|p:&ogma::bytecode::Program|p.bodies().iter().map(|b|b.code.len()).sum::<usize>();
    assert!(count(&opt)<count(&plain));
    for s in ["print(1/0);","print(9223372036854775807+1);","print(false && (1/0==0));"]{
        let a=ogma::vm::execute(&compile(s).unwrap(),100);
        let b=ogma::vm::execute(&ogma::compile_optimized(s).unwrap(),100);
        match (a,b){(Ok(a),Ok(b))=>assert_eq!(a.output,b.output),(Err(a),Err(b))=>assert_eq!(a,b),_=>panic!("optimization changed semantics")}
    }
}
#[test]
fn host_output_is_bounded_and_fallible(){
    use ogma::vm::{Limits,OutputSink,execute_to};
    struct Sink{n:usize}
    impl OutputSink for Sink{fn emit(&mut self,_:Value)->Result<(),String>{self.n+=1;Ok(())}}
    let p=compile("print(1);print(2);").unwrap();let mut sink=Sink{n:0};
    assert!(execute_to(&p,Limits{output_values:1,..Default::default()},&mut sink).is_err());assert_eq!(sink.n,1);
    struct Reject;
    impl OutputSink for Reject{fn emit(&mut self,_:Value)->Result<(),String>{Err("denied".into())}}
    assert!(execute_to(&p,Limits::default(),&mut Reject).unwrap_err().message.contains("denied"));
}

#[test]
fn utf8_strings_functions_and_codec(){
    use ogma::bytecode::{codec,VerifyLimits};
    let src=r#"fn greet(x: string) -> string {return "你好, " + x;} let empty: string; print(empty); print(greet("Rust")); print("é" == "é"); print("a" != "b");"#;
    let p=compile(src).unwrap();let bytes=codec::encode(&p).unwrap();let decoded=codec::decode(&bytes,VerifyLimits::default()).unwrap();
    let expected=vec![Value::String("".into()),Value::String("你好, Rust".into()),Value::Bool(true),Value::Bool(true)];
    assert_eq!(ogma::vm::execute(&decoded,1000).unwrap().output,expected);
    assert_eq!(ogma::vm::execute(&ogma::compile_optimized(src).unwrap(),1000).unwrap().output,expected);
    for n in 0..bytes.len(){assert!(codec::decode(&bytes[..n],VerifyLimits::default()).is_err());}
}
#[test]
fn string_limits_and_errors(){
    use ogma::vm::{Limits,execute_with_limits};
    let p=compile(r#"let mut s="a"; while true {s=s+s;}"#).unwrap();
    assert!(execute_with_limits(&p,Limits{string_alloc_bytes:6,..Default::default()}).unwrap_err().message.contains("allocation budget"));
    let p=compile(r#"print("abc"); print("abc");"#).unwrap();
    assert!(execute_with_limits(&p,Limits{output_bytes:5,..Default::default()}).unwrap_err().message.contains("output byte"));
    assert!(compile(r#"print("x"+1);"#).is_err());
    assert!(compile("print(\"unclosed);").is_err());
    let large=format!("print(\"{}\");","x".repeat(65537));assert!(compile(&large).is_err());
}

#[test]
fn arrays_functions_and_roundtrip(){
    use ogma::bytecode::{codec,VerifyLimits};
    let src=r#"fn sum(a: int[]) -> int {let mut i=0;let mut total=0;while i<len(a) {total=total+a[i];i=i+1;}return total;} let empty: int[];print(len(empty));let values=[1,2,3*4];print(sum(values));print(["你好","Rust"][1]);"#;
    let expected=vec![Value::Int(0),Value::Int(15),Value::String("Rust".into())];
    let p=ogma::compile_optimized(src).unwrap();let bytes=codec::encode(&p).unwrap();let decoded=codec::decode(&bytes,VerifyLimits::default()).unwrap();
    assert_eq!(ogma::vm::execute(&decoded,1000).unwrap().output,expected);
    assert_eq!(run(src,1000).unwrap().output,expected);
    assert_eq!(codec::encode(&decoded).unwrap(),bytes);
}
#[test]
fn array_bounds_types_and_budgets(){
    use ogma::vm::{Limits,execute_with_limits};
    for src in ["let x=[];","let x=[1,true];","let x=[[1],[true]];","print([1][true]);","print(len(1));","print([1]==[1]);","fn f(x: int[]) -> int {return len(x);} print(f([true]));"]{assert!(compile(src).is_err(),"{src}");}
    for src in ["print([1][-1]);","print([1][1]);","let x: int[]; print(x[0]);"]{assert!(run(src,100).unwrap_err().message.contains("out of bounds"));}
    let p=compile("while true {let x=[1,2];}").unwrap();assert!(execute_with_limits(&p,Limits{array_alloc_elements:3,..Default::default()}).unwrap_err().message.contains("allocation budget"));
    let p=compile("print([1,2]);print([3,4]);").unwrap();assert!(execute_with_limits(&p,Limits{output_array_elements:3,..Default::default()}).unwrap_err().message.contains("output array element"));
}

#[test]
fn explicit_host_capabilities_and_binary_roundtrip(){
    use ogma::{bytecode::{codec,VerifyLimits,HostSignature,Type},vm::{self,Limits,host::Registry}};
    let p=compile("extern fn double(n: int) -> int; print(double(21));").unwrap();
    assert!(vm::execute(&p,100).unwrap_err().message.contains("not registered"));
    let bytes=codec::encode(&p).unwrap();let decoded=codec::decode(&bytes,VerifyLimits::default()).unwrap();
    assert_eq!(codec::encode(&decoded).unwrap(),bytes);
    let mut h=Registry::new();h.register(HostSignature{name:"double".into(),params:vec![Type::Int],result:Type::Int},|args|{
        match args{[Value::Int(n)]=>Ok(Value::Int(n*2)),_=>Err("invalid".into())}
    }).unwrap();
    let mut out=Vec::new();vm::execute_with_host(&decoded,Limits::default(),&mut out,&mut h).unwrap();
    assert_eq!(out,vec![Value::Int(42)]);
    assert!(vm::execute_with_host(&decoded,Limits{host_calls:0,..Limits::default()},&mut out,&mut h).unwrap_err().message.contains("host call limit"));
    let p=compile("extern fn double(n: bool) -> int; print(double(true));").unwrap();
    assert!(vm::execute_with_host(&p,Limits::default(),&mut out,&mut h).unwrap_err().message.contains("signature mismatch"));
}
#[test]
fn host_result_contracts(){
    use ogma::{bytecode::{HostSignature,Type},vm::{self,Limits,host::Registry}};
    let mut h=Registry::new();
    h.register(HostSignature{name:"bad".into(),params:vec![],result:Type::Float},|_|Ok(Value::Float(f64::NAN))).unwrap();
    let p=compile("extern fn bad() -> float; print(bad());").unwrap();
    assert!(vm::execute_with_host(&p,Limits::default(),&mut Vec::new(),&mut h).unwrap_err().message.contains("non-finite"));
    let mut h=Registry::new();h.register(HostSignature{name:"bad".into(),params:vec![],result:Type::String},|_|Ok(Value::String("too long".into()))).unwrap();
    let p=compile("extern fn bad() -> string; print(bad());").unwrap();
    assert!(vm::execute_with_host(&p,Limits{string_alloc_bytes:1,..Limits::default()},&mut Vec::new(),&mut h).unwrap_err().message.contains("allocation budget"));
    assert!(compile("extern fn x(a: int,a: int) -> int;").is_err());
    assert!(compile("{extern fn x() -> int;}").is_err());
}

#[test]
fn resumable_sessions_match_one_shot_and_keep_metrics(){
    use ogma::vm::{self,Limits,Session,Progress,host::Deny};
    let p=compile("fn fact(n: int) -> int {if n<=1 {return 1;} return n*fact(n-1);} print(fact(6)); print([1,2,3]);").unwrap();
    let expected=vm::execute(&p,1000).unwrap();
    for slice in [1,2,7,128]{
        let mut out=Vec::new();let mut host=Deny;
        let mut session=Session::new(&p,Limits{fuel:1000,..Default::default()},&mut out,&mut host).unwrap();
        assert_eq!(session.run_slice(0),Ok(Progress::Paused));
        assert_eq!(session.metrics().steps,0);
        while session.run_slice(slice).unwrap()==Progress::Paused{}
        let metrics=session.metrics();
        assert_eq!(metrics.steps,expected.steps);assert_eq!(metrics.calls,6);
        assert_eq!(metrics.peak_call_depth,6);assert_eq!(metrics.output_values,2);
        assert_eq!(metrics.array_alloc_elements,3);
        assert_eq!(session.run_slice(1),Ok(Progress::Halted));assert_eq!(session.metrics(),metrics);
        drop(session);assert_eq!(out,expected.output);
    }
}
#[test]
fn session_errors_are_terminal_and_fuel_is_global(){
    use ogma::vm::{Limits,Session,Progress,host::Deny};
    let p=compile("print(1); while true {}").unwrap();
    let mut out=Vec::new();let mut host=Deny;
    let mut s=Session::new(&p,Limits{fuel:7,..Default::default()},&mut out,&mut host).unwrap();
    assert_eq!(s.run_slice(3),Ok(Progress::Paused));assert_eq!(s.run_slice(4),Ok(Progress::Paused));
    let err=s.run_slice(1).unwrap_err();assert!(err.message.contains("instruction budget exhausted"));
    assert_eq!(s.run_slice(999).unwrap_err(),err);assert_eq!(s.metrics().steps,7);drop(s);assert_eq!(out,vec![Value::Int(1)]);
    use ogma::{bytecode::{HostSignature,Type},vm::host::Registry};
    let p=compile("extern fn fail() -> int; print(fail());").unwrap();
    let mut count=0;let mut host=Registry::new();host.register(HostSignature{name:"fail".into(),params:vec![],result:Type::Int},|_|{count+=1;Err("denied".into())}).unwrap();
    let mut out=Vec::new();let mut s=Session::new(&p,Limits::default(),&mut out,&mut host).unwrap();
    let e=s.run_slice(100).unwrap_err();assert_eq!(s.run_slice(100).unwrap_err(),e);assert_eq!(s.metrics().host_calls,1);
    drop(s);drop(host);assert_eq!(count,1);
}

#[test]
fn shared_cfg_prunes_dead_paths_without_changing_faults(){
    use ogma::{bytecode::{codec,VerifyLimits},vm};
    let src="fn f(n: int) -> int { if false {return 1/0;} if 2+3==5 {return n+1;} return 99;} print(f(4));";
    let p=compile(src).unwrap();let opt=ogma::compile_optimized(src).unwrap();
    let a=vm::execute(&p,1000).unwrap();let b=vm::execute(&opt,1000).unwrap();
    assert_eq!(a.output,b.output);assert_eq!(b.output,vec![Value::Int(5)]);assert!(b.steps<a.steps);
    let count=|p:&ogma::bytecode::Program|p.bodies().iter().map(|b|b.code.len()).sum::<usize>();
    assert!(count(&opt)<count(&p));let data=codec::encode(&opt).unwrap();assert_eq!(vm::execute(&codec::decode(&data,VerifyLimits::default()).unwrap(),1000).unwrap().output,b.output);
    for seed in 0..64 {
        let s=format!("let mut x={seed}; while x<64 {{if false {{print(1/0);}} x=x+1;}} print(x);");
        let p=compile(&s).unwrap();let q=ogma::compile_optimized(&s).unwrap();
        assert_eq!(vm::execute(&p,2000).unwrap().output,vm::execute(&q,2000).unwrap().output);
    }
}

#[test]
fn rejects_combined_expression_depth_and_slot_type_conflicts(){
    let mut expression="1".to_string();
    for _ in 0..3{expression=format!("({expression}{})","+1".repeat(60));}
    let src=format!("print({expression});");
    assert!(compile(&src).unwrap_err().message.contains("expression tree depth"));
    use ogma::bytecode::{Instruction::*,Located,Program,VerifyLimits};
    let ops=vec![Push(Value::Bool(true)),JumpFalse(5),Push(Value::Int(1)),Store(0),Jump(7),Push(Value::Bool(true)),Store(0),Halt];
    let code=ops.into_iter().map(|instruction|Located{instruction,span:ogma::Span{start:0,end:0}}).collect();
    assert!(Program::new(code,1,VerifyLimits::default()).is_err());
}
#[test]
fn work_budget_accounts_for_expensive_operations(){
    use ogma::vm::{Limits,execute_with_limits};
    let p=compile(&format!("print(\"{}\" == \"{}\");","x".repeat(1024),"x".repeat(1024))).unwrap();
    assert!(execute_with_limits(&p,Limits{work:100,..Default::default()}).unwrap_err().message.contains("work budget"));
    assert_eq!(execute_with_limits(&p,Limits::default()).unwrap().output,vec![Value::Bool(true)]);
    let p=compile("print([1,2,3,4]);").unwrap();
    assert!(execute_with_limits(&p,Limits{work:10,..Default::default()}).unwrap_err().message.contains("work budget"));
}

#[test]
fn modern_bindings_ranges_and_loop_control(){
    let src=r#"
fn sum(n: int) -> int {
    let mut total: int = 0
    for i in 0..n {
        if i == 2 { continue }
        else if i == 5 { break }
        total = total + i
    }
    return total
}
let mut n = 0
loop {
    n = n + 1
    if n == 3 { break }
}
print(sum(10))
print(n)
print(
    1 +
    2
)
"#;
    let expected=vec![Value::Int(8),Value::Int(3),Value::Int(3)];
    assert_eq!(run(src,1000).unwrap().output,expected);
    assert_eq!(ogma::vm::execute(&ogma::compile_optimized(src).unwrap(),1000).unwrap().output,expected);
    for s in ["let x=1; x=2;","fn f(x: int)->int{x=2;return x;}","break;","continue;","for i in 0..2 {i=1;}","for i in true..2 {}","int x;","let x=1 let y=2"]{assert!(compile(s).is_err(),"{s}");}
    assert_eq!(run("for i in 9223372036854775806..9223372036854775807 {print(i)}",100).unwrap().output,vec![Value::Int(9223372036854775806)]);
}
#[test]
fn range_bounds_once_and_nested_loop_control(){
    let s="let mut n=3; for i in 0..n {n=n-1; for j in 0..2 {if j==0 {continue;} print(i);break;}}";
    assert_eq!(run(s,500).unwrap().output,vec![Value::Int(0),Value::Int(1),Value::Int(2)]);
}

#[test]
fn conditional_values_tail_returns_and_expression_functions(){
    let source=r#"
fn sign(x: int,) -> int = if x < 0 { -1 } else if x == 0 { 0 } else { 1 }
fn twice(x: int) -> int {
    x * 2
}
fn choose(flag: bool) -> int {
    let a = if flag { 4 } else { 1 / 0 }
    a + 1
}
let x = if true { twice(3,) } else { 0 }
print(x)
print(sign(-8))
print(sign(0))
print(sign(2))
print(choose(true))
print([1, 2,][0])
"#;
    let expected=vec![Value::Int(6),Value::Int(-1),Value::Int(0),Value::Int(1),Value::Int(5),Value::Int(1)];
    assert_eq!(run(source,1000).unwrap().output,expected);
    assert_eq!(ogma::vm::execute(&ogma::compile_optimized(source).unwrap(),1000).unwrap().output,expected);
    for source in ["let x=if true {1} else {false};","let x=if 1 {1} else {2};","let x=if true {1};","fn f()->int {1;}"]{
        assert!(compile(source).is_err(),"{source}");
    }
    assert!(run("fn f()->int=if false {1} else {1/0};print(f());",100).unwrap_err().message.contains("zero"));
}

#[test]
fn match_exhaustiveness_and_single_subject_evaluation(){
    let src=r#"
fn classify(n: int) -> string = match n {
    -1 => "negative",
    0 => "zero",
    _ => "other",
}
fn flag(b: bool) -> int = match b {
    true => 1,
    false => 2,
}
print(classify(-1))
print(classify(0))
print(classify(5))
print(flag(false))
print(match 'a' { 'a' => 7, _ => 1/0 })
"#;
    let expected=vec![Value::String("negative".into()),Value::String("zero".into()),Value::String("other".into()),Value::Int(2),Value::Int(7)];
    assert_eq!(run(src,1000).unwrap().output,expected);
    assert_eq!(ogma::vm::execute(&ogma::compile_optimized(src).unwrap(),1000).unwrap().output,expected);
    for s in ["print(match 1 {1=>2})","print(match true {true=>1})","print(match true {true=>1,true=>2,_=>3})","print(match 1 {_=>2,1=>3})","print(match 1 {true=>2,_=>3})","print(match true {true=>1,false=>false})","print(match 1.0 {_=>1})"]{
        assert!(compile(s).is_err(),"{s}");
    }
    use ogma::{bytecode::{HostSignature,Type},vm::{self,Limits,host::Registry}};
    let p=compile("extern fn next()->int; print(match next() {0=>1,1=>2,_=>3})").unwrap();
    let mut count=0;let mut host=Registry::new();host.register(HostSignature{name:"next".into(),params:vec![],result:Type::Int},|_|{count+=1;Ok(Value::Int(1))}).unwrap();
    let mut out=Vec::new();vm::execute_with_host(&p,Limits::default(),&mut out,&mut host).unwrap();
    drop(host);assert_eq!(count,1);assert_eq!(out,vec![Value::Int(2)]);
}
#[test]
fn exact_mixed_numeric_comparison_and_minimum_literal(){
    let src="print(-9223372036854775808); print(9007199254740993 == 9007199254740992.0); print(9223372036854775807 < 9223372036854775808.0); print(-1 > -1.5); print(-1.5 < -1);";
    let expected=vec![Value::Int(i64::MIN),Value::Bool(false),Value::Bool(true),Value::Bool(true),Value::Bool(true)];
    assert_eq!(run(src,1000).unwrap().output,expected);
    assert_eq!(ogma::vm::execute(&ogma::compile_optimized(src).unwrap(),1000).unwrap().output,expected);
    assert!(compile("print(9223372036854775808)").is_err());
    assert!(run("print(--9223372036854775808)",100).unwrap_err().message.contains("overflow"));
}


#[test]
fn stack_exhaustion_does_not_invoke_host_or_enter_an_impossible_call(){
    use ogma::{bytecode::{HostSignature,Type},vm::{self,Limits,Session,host::Registry}};
    for source in [
        "extern fn tick()->int; fn f()->int = 2 + tick(); print(1 + f());",
        "extern fn tick()->int; fn g()->int = tick(); fn f()->int = 2 + g(); print(1 + f());",
    ]{
        let p=compile(source).unwrap();
        assert_eq!(p.max_stack(),2);
        let mut calls=0;
        let mut host=Registry::new();
        host.register(HostSignature{name:"tick".into(),params:vec![],result:Type::Int},|_|{calls+=1;Ok(Value::Int(3))}).unwrap();
        let mut out=Vec::new();
        let mut session=Session::new(&p,Limits{stack:2,..Default::default()},&mut out,&mut host).unwrap();
        let e=session.run_slice(100).unwrap_err();
        assert!(e.message.contains("stack limit"),"{}",e.message);
        assert_eq!(session.metrics().host_calls,0);
        assert_eq!(session.run_slice(100).unwrap_err(),e);
        drop(session);drop(host);assert_eq!(calls,0);assert!(out.is_empty());
    }
    let p=compile("fn f()->int = 2; print(1 + f());").unwrap();
    assert_eq!(vm::execute_with_limits(&p,Limits{stack:2,..Default::default()}).unwrap().output,vec![Value::Int(3)]);
}


#[test]
fn runtime_stack_limit_tracks_executed_paths_not_static_module_maximum(){
    use ogma::vm::{self,Limits};
    let p=compile("fn unused()->int = 1 + (2 + 3); print(7);").unwrap();
    assert!(p.max_stack()>1);
    let limits=Limits{stack:1,..Default::default()};
    assert_eq!(vm::execute_with_limits(&p,limits).unwrap().output,vec![Value::Int(7)]);
    let p=compile("print(if true { 1 } else { 2 + 3 });").unwrap();
    assert_eq!(vm::execute_with_limits(&p,limits).unwrap().output,vec![Value::Int(1)]);
    let p=compile("print(if false { 1 } else { 2 + 3 });").unwrap();
    assert!(vm::execute_with_limits(&p,limits).unwrap_err().message.contains("stack limit"));
    let p=compile("let a: int[];").unwrap();
    assert!(vm::execute_with_limits(&p,Limits{stack:0,..Default::default()}).unwrap_err().message.contains("stack limit"));
}

#[test]
fn lexical_slots_are_recycled_without_aliasing_live_values_or_types(){
    use ogma::{bytecode::codec,vm::{self,Limits}};
    let mut source=String::new();
    for i in 0..100{
        source.push_str(&format!("{{let x = {i}; print(x);}}"));
    }
    let p=compile(&source).unwrap();
    assert_eq!(p.slot_count(),1);
    let out=vm::execute_with_limits(&p,Limits{slots:1,..Default::default()}).unwrap();
    assert_eq!(out.output,(0..100).map(Value::Int).collect::<Vec<_>>());

    let source="let x = 10; {let x = 20; print(x);} {let y = true; print(y);} {let z = 30; print(z);} print(x);";
    let p=compile(source).unwrap();
    assert_eq!(p.slot_count(),3);
    assert_eq!(vm::execute(&p,1000).unwrap().output,vec![Value::Int(20),Value::Bool(true),Value::Int(30),Value::Int(10)]);

    let source="for i in 0..2 {let x = match i {0=>7,_=>8}; print(x);} for i in 0..2 {let y = match i {0=>9,_=>10}; print(y);}";
    let p=compile(source).unwrap();
    assert_eq!(p.slot_count(),3);
    assert_eq!(vm::execute(&p,1000).unwrap().output,vec![Value::Int(7),Value::Int(8),Value::Int(9),Value::Int(10)]);
    assert_eq!(codec::encode(&p).unwrap(),codec::encode(&compile(source).unwrap()).unwrap());
}

#[test]
fn arrays_validate_scalar_invariants_and_cache_logical_resource_costs(){
    use ogma::{bytecode::{Array,Scalar,Type,HostSignature,MAX_STRING_BYTES},vm::{self,Limits,host::Registry}};
    assert!(Array::new(Scalar::Float,vec![Value::Float(f64::INFINITY)]).unwrap_err().contains("non-finite"));
    assert!(Array::new(Scalar::String,vec![Value::String("x".repeat(MAX_STRING_BYTES+1).into())]).is_err());
    assert!(Array::new(Scalar::String,vec![Value::Int(1)]).is_err());
    let shared:std::sync::Arc<str>="abc".into();
    let a=Array::new(Scalar::String,vec![Value::String(shared.clone()),Value::String(shared)]).unwrap();
    assert_eq!(a.string_bytes(),6);
    assert_eq!(Value::Array(a.clone()).string_bytes(),6);
    let p=compile("extern fn strings()->string[]; let a=strings(); print(a); print(a);").unwrap();
    let mut host=Registry::new();
    host.register(HostSignature{name:"strings".into(),params:vec![],result:Type::Array(Scalar::String)},move |_|Ok(Value::Array(a.clone()))).unwrap();
    let mut out=Vec::new();
    let limits=Limits{string_alloc_bytes:6,output_bytes:11,..Limits::default()};
    let e=vm::execute_with_host(&p,limits,&mut out,&mut host).unwrap_err();
    assert!(e.message.contains("output byte limit"));assert_eq!(out.len(),1);
    let limits=Limits{string_alloc_bytes:5,..Limits::default()};
    assert!(vm::execute_with_host(&p,limits,&mut Vec::new(),&mut host).unwrap_err().message.contains("allocation budget"));
}

#[test]
fn large_integer_matches_dispatch_logarithmically_and_evaluate_one_arm(){
    use ogma::{bytecode::{codec,VerifyLimits,HostSignature,Type},vm::{self,Limits,host::Registry}};
    let mut source=String::from("extern fn observe(n:int)->int; fn choose(n:int)->int = match n {");
    // Deliberately reverse source order and include the signed boundaries.
    source.push_str("-9223372036854775808=>observe(1000),9223372036854775807=>observe(1001),");
    for i in (0..125).rev(){source.push_str(&format!("{i}=>observe({i}),"));}
    source.push_str("_=>observe(-1),}; print(choose(124));print(choose(0));print(choose(-5));print(choose(9223372036854775807));print(choose(-9223372036854775808));");
    let p=compile(&source).unwrap();
    let q=ogma::optimizer::optimize_default(&p,VerifyLimits::default()).unwrap();
    let q=codec::decode(&codec::encode(&q).unwrap(),VerifyLimits::default()).unwrap();
    for program in [&p,&q]{
        let mut seen=Vec::new();let mut out=Vec::new();
        let mut host=Registry::new();
        host.register(HostSignature{name:"observe".into(),params:vec![Type::Int],result:Type::Int},|args|{
            seen.push(args[0].clone());Ok(args[0].clone())
        }).unwrap();
        let steps=vm::execute_with_host(program,Limits{fuel:300,..Default::default()},&mut out,&mut host).unwrap();
        drop(host);
        let expected=vec![Value::Int(124),Value::Int(0),Value::Int(-1),Value::Int(1001),Value::Int(1000)];
        assert_eq!(seen,expected);assert_eq!(out,expected);
        assert!(steps<300);
    }
    assert!(compile("print(match 0 {0=>1,1=>2,2=>3,3=>4,4=>5,5=>6,6=>7,7=>8,0=>9,_=>0});").unwrap_err().message.contains("duplicate match pattern"));
}

#[test]
fn cancel_is_terminal_and_does_not_repeat_delivered_effects(){
    use ogma::vm::{Limits,Session,Progress,host::Deny};
    let p=compile("print(1); while true {}").unwrap();
    let mut out=Vec::new();let mut host=Deny;
    let mut s=Session::new(&p,Limits::default(),&mut out,&mut host).unwrap();
    assert_eq!(s.run_slice(2),Ok(Progress::Paused));
    let before=s.metrics();assert_eq!(before.output_values,1);
    assert!(s.cancel());assert!(!s.cancel());
    let e=s.run_slice(0).unwrap_err();assert!(e.message.contains("cancelled"));
    assert_eq!(s.run_slice(100).unwrap_err(),e);assert_eq!(s.metrics(),before);
    drop(s);assert_eq!(out,vec![Value::Int(1)]);
    let p=compile("print(2);").unwrap();
    let mut s=Session::new(&p,Limits::default(),&mut out,&mut host).unwrap();
    assert_eq!(s.run_slice(100),Ok(Progress::Halted));assert!(!s.cancel());
    assert_eq!(s.run_slice(0),Ok(Progress::Halted));
}
#[cfg(panic="unwind")]
#[test]
fn caught_host_and_sink_panics_poison_the_session(){
    use ogma::{bytecode::{HostSignature,Type},vm::{Limits,Session,OutputSink,host::{Registry,Deny}}};
    use std::panic::{catch_unwind,AssertUnwindSafe};
    let p=compile("extern fn fail()->int; print(fail());").unwrap();
    let mut host=Registry::new();let mut calls=0;
    host.register(HostSignature{name:"fail".into(),params:vec![],result:Type::Int},|_|{
        calls+=1;panic!("host panic")
    }).unwrap();
    let mut out=Vec::new();
    let mut s=Session::new(&p,Limits::default(),&mut out,&mut host).unwrap();
    assert!(catch_unwind(AssertUnwindSafe(||s.run_slice(100))).is_err());
    let before=s.metrics();assert_eq!(before.host_calls,1);
    let e=s.run_slice(100).unwrap_err();assert!(e.message.contains("unwind"));
    assert_eq!(s.run_slice(0).unwrap_err(),e);assert_eq!(s.metrics(),before);
    drop(s);drop(host);assert_eq!(calls,1);assert!(out.is_empty());

    struct Sink(usize);
    impl OutputSink for Sink{
        fn emit(&mut self,_:Value)->Result<(),String>{self.0+=1;panic!("sink panic")}
    }
    let p=compile("print(1); print(2);").unwrap();
    let mut sink=Sink(0);let mut host=Deny;
    let mut s=Session::new(&p,Limits::default(),&mut sink,&mut host).unwrap();
    assert!(catch_unwind(AssertUnwindSafe(||s.run_slice(100))).is_err());
    assert!(s.run_slice(100).unwrap_err().message.contains("unwind"));
    drop(s);assert_eq!(sink.0,1);
}

#[test]
fn opt_in_tail_calls_reuse_frames_without_weakening_non_tail_limits(){
    use ogma::vm::{Limits,Session,Progress,host::Deny};
    let p=compile("fn even(n:int)->bool {if n==0 {return true;} return odd(n-1);} fn odd(n:int)->bool {if n==0 {return false;} return even(n-1);} print(even(10000));").unwrap();
    let limits=Limits{call_depth:1,slots:1,..Default::default()};
    let mut out=Vec::new();let mut host=Deny;
    let mut normal=Session::new(&p,limits,&mut out,&mut host).unwrap();
    assert!(normal.run_slice(u64::MAX).is_err());drop(normal);
    let mut session=Session::new(&p,limits,&mut out,&mut host).unwrap().with_tail_calls();
    loop{if session.run_slice(97).unwrap()==Progress::Halted{break;}}
    let metrics=session.metrics();assert_eq!(metrics.tail_calls,10000);
    assert_eq!(metrics.peak_call_depth,1);assert_eq!(metrics.peak_slots,1);
    drop(session);assert_eq!(out,vec![Value::Bool(true)]);
    let p=compile("fn sum(n:int)->int {if n==0 {return 0;} return n+sum(n-1);} print(sum(3));").unwrap();
    let mut out=Vec::new();
    let mut session=Session::new(&p,Limits{call_depth:1,..Default::default()},&mut out,&mut host).unwrap().with_tail_calls();
    assert!(session.run_slice(100).unwrap_err().message.contains("call depth"));
    assert_eq!(session.metrics().tail_calls,0);
    let p=compile("fn forever(n:int)->int = forever(n); print(forever(1));").unwrap();
    let mut session=Session::new(&p,Limits{fuel:50,..limits},&mut out,&mut host).unwrap().with_tail_calls();
    assert!(session.run_slice(100).unwrap_err().message.contains("instruction budget"));
    assert!(session.metrics().tail_calls>0);
}

#[test]
fn nested_arrays_preserve_exact_types_and_bound_logical_expansion(){
    use ogma::{bytecode::{codec,VerifyLimits,Array,Type,Scalar,MAX_ARRAY_RANK,MAX_LOGICAL_ARRAY_ELEMENTS},vm::{self,Limits}};
    let source="fn first(a:int[][])->int = a[0][0]; let a=[[1,2],[3]]; print(first(a));print(len(a));print(len(a[1]));let empty:int[][];print(len(empty));";
    let p=compile(source).unwrap();
    let q=ogma::optimizer::optimize_default(&p,VerifyLimits::default()).unwrap();
    let expected=vec![Value::Int(1),Value::Int(2),Value::Int(1),Value::Int(0)];
    for p in [&p,&q]{
        let bytes=codec::encode(p).unwrap();assert_eq!(bytes[5],6);
        let q=codec::decode(&bytes,VerifyLimits::default()).unwrap();
        assert_eq!(codec::encode(&q).unwrap(),bytes);
        assert_eq!(vm::execute(&q,1000).unwrap().output,expected);
        let mut old=bytes;old[5]=4;assert!(codec::decode(&old,VerifyLimits::default()).is_err());
    }
    let p=ogma::compile_named("nested.ogm",source).unwrap();
    let bytes=codec::encode(&p).unwrap();assert_eq!(bytes[5],7);
    assert!(codec::decode(&bytes,VerifyLimits::default()).unwrap().source_map().is_some());
    assert!(compile("let a:int[][]=[1];").is_err());
    assert!(compile("let a:int[][][][][][][][][];").is_err());
    assert!(Type::from_rank(Scalar::Int,MAX_ARRAY_RANK+1).is_none());
    let p=compile("let a=[1,2]; print([a,a]);").unwrap();
    assert!(vm::execute_with_limits(&p,Limits{output_array_elements:5,..Default::default()}).unwrap_err().message.contains("output array element"));
    let v=vm::execute_with_limits(&p,Limits{output_array_elements:6,..Default::default()}).unwrap().output.pop().unwrap();
    let Value::Array(v)=v else{panic!("expected array")};
    assert_eq!(v.logical_elements(),6);
    assert_eq!(v.element_type(),Type::Array(Scalar::Int));
    let leaf=Value::Array(Array::new(Scalar::Int,vec![Value::Int(1);1024]).unwrap());
    // Each repeated Arc is counted in the logical expansion.
    assert!(1024*(1024+1)>MAX_LOGICAL_ARRAY_ELEMENTS);
    assert!(Array::from_values(leaf.ty(),vec![leaf;1024]).unwrap_err().contains("logical array size"));
    let p=compile("let a=[[\"abc\"],[\"é\"]];print(a);").unwrap();
    assert!(vm::execute_with_limits(&p,Limits{output_bytes:4,..Default::default()}).unwrap_err().message.contains("output byte"));
    assert!(vm::execute_with_limits(&p,Limits{output_bytes:5,..Default::default()}).is_ok());
}

#[test]
fn direct_function_invocation_is_typed_bounded_and_skips_module_entry(){
    use ogma::{bytecode::{codec,VerifyLimits,Array,Scalar},vm::{self,Limits,Session,Progress,host::Deny}};
    let p=compile("print(999); fn inc(n:int)->int = n+1; fn echo(a:string[])->string[] = a; fn loopdown(n:int)->int {if n==0 {return 7;} return loopdown(n-1);}").unwrap();
    let p=codec::decode(&codec::encode(&p).unwrap(),VerifyLimits::default()).unwrap();
    let id=|name:&str|p.bodies().iter().position(|b|b.name==name).unwrap();
    let mut out=Vec::new();let mut host=Deny;
    assert_eq!(vm::invoke_with_host(&p,id("inc"),&[Value::Int(41)],Limits::default(),&mut out,&mut host).unwrap(),Value::Int(42));
    assert!(out.is_empty());
    assert!(Session::invoke(&p,0,&[],Limits::default(),&mut out,&mut host).is_err());
    assert!(Session::invoke(&p,id("inc"),&[Value::Bool(true)],Limits::default(),&mut out,&mut host).is_err());
    assert!(Session::invoke(&p,id("inc"),&[Value::Int(1)],Limits{call_depth:0,..Default::default()},&mut out,&mut host).is_err());
    let arg=Value::Array(Array::new(Scalar::String,vec![Value::String("abc".into())]).unwrap());
    assert!(Session::invoke(&p,id("echo"),std::slice::from_ref(&arg),Limits{string_alloc_bytes:2,..Default::default()},&mut out,&mut host).is_err());
    let mut s=Session::invoke(&p,id("echo"),std::slice::from_ref(&arg),Limits{output_bytes:2,..Default::default()},&mut out,&mut host).unwrap();
    assert!(s.run_slice(100).unwrap_err().message.contains("output byte"));assert!(s.result().is_none());drop(s);
    let mut s=Session::invoke(&p,id("loopdown"),&[Value::Int(500)],Limits{call_depth:1,..Default::default()},&mut out,&mut host).unwrap().with_tail_calls();
    assert_eq!(s.result(),None);
    loop{if s.run_slice(37).unwrap()==Progress::Halted{break;}}
    assert_eq!(s.result(),Some(&Value::Int(7)));assert_eq!(s.metrics().peak_call_depth,1);
    assert_eq!(s.metrics().tail_calls,500);assert_eq!(s.metrics().output_values,1);
    drop(s);assert!(out.is_empty());
    let mut s=Session::invoke(&p,id("inc"),&[Value::Int(1)],Limits::default(),&mut out,&mut host).unwrap();
    assert!(s.cancel());assert!(s.result().is_none());
}

#[test]
fn separate_bytecode_libraries_link_typed_imports_and_relocate_calls(){
    use ogma::{bytecode::{codec,VerifyLimits,link::{self,Library,Binding}},vm};
    let limits=VerifyLimits::default();
    let decode=|name,source|codec::decode(&codec::encode(&ogma::compile_named(name,source).unwrap()).unwrap(),limits).unwrap();
    let main=decode("main.ogm","extern fn twice(n:int)->int; print(twice(20));");
    let lib=decode("math.ogm","print(999); extern fn increment(n:int)->int; fn helper(n:int)->int = increment(n); fn twice(n:int)->int = helper(n)+helper(n);");
    let dep=decode("base.ogm","fn inc(n:int)->int = n+1;");
    let libraries=[Library{namespace:"math",program:&lib},Library{namespace:"base",program:&dep}];
    let id=|p:&ogma::bytecode::Program,name:&str|p.bodies().iter().position(|b|b.name==name).unwrap();
    let bindings=[Binding{import:"twice",library:0,function:id(&lib,"twice")},Binding{import:"increment",library:1,function:id(&dep,"inc")}];
    let linked=link::link(&main,&libraries,&bindings,limits).unwrap();
    assert_eq!(vm::execute(&linked,1000).unwrap().output,vec![Value::Int(42)]);
    let optimized=ogma::optimizer::optimize_default(&linked,limits).unwrap();
    let encoded=codec::encode(&optimized).unwrap();
    assert_eq!(vm::execute(&codec::decode(&encoded,limits).unwrap(),1000).unwrap().output,vec![Value::Int(42)]);
    assert_eq!(codec::encode(&link::link(&main,&libraries,&bindings,limits).unwrap()).unwrap(),codec::encode(&linked).unwrap());
    assert!(link::link(&main,&libraries,&[Binding{import:"missing",library:0,function:1}],limits).is_err());
    assert!(link::link(&main,&libraries,&[Binding{import:"twice",library:0,function:0}],limits).is_err());
    assert!(link::link(&main,&libraries,&bindings,VerifyLimits{instructions:1,..limits}).is_err());
    assert!(vm::execute(&link::link(&main,&libraries,&[],limits).unwrap(),1000).is_err());
    let wrong=decode("wrong.ogm","fn f(n:bool)->int = 1;");
    assert!(link::link(&main,&[Library{namespace:"wrong",program:&wrong}],&[Binding{import:"twice",library:0,function:1}],limits).unwrap_err().message.contains("signature"));
    let bad=decode("fault.ogm","fn f(n:int)->int = n/0;");
    let linked=link::link(&main,&[Library{namespace:"bad",program:&bad}],&[Binding{import:"twice",library:0,function:1}],limits).unwrap();
    let e=vm::execute(&linked,1000).unwrap_err();
    assert_eq!(linked.source_map().unwrap().locate(e.span).unwrap().source,"fault.ogm");
    let unmapped=compile("fn f(n:int)->int = n;").unwrap();
    assert!(link::link(&main,&[Library{namespace:"unmapped",program:&unmapped}],&[],limits).is_err());
}

#[test]
fn function_retention_remaps_recursion_and_audits_external_capabilities(){
    use ogma::{bytecode::{codec,link,VerifyLimits},vm::{self,Limits,host::Deny}};
    let source="extern fn forbidden()->int; extern fn extra()->int; fn unused()->int = forbidden(); fn a(n:int)->int {if n==0 {return 7;} return b(n-1);} fn b(n:int)->int = a(n); fn exported()->int = extra(); print(a(4));";
    let p=ogma::compile_named("retain.ogm",source).unwrap();
    let id=|name:&str|p.bodies().iter().position(|b|b.name==name).unwrap();
    let limits=VerifyLimits::default();
    let analysis=link::reachability(&p,&[]).unwrap();
    assert_eq!(analysis.bodies.len(),3);assert!(analysis.hosts.is_empty());
    let analysis=link::reachability(&p,&[id("exported")]).unwrap();
    assert_eq!(analysis.hosts.len(),1);assert_eq!(analysis.hosts[0].name,"extra");
    let (q,remap)=link::retain(&p,&[],limits).unwrap();
    assert_eq!(q.bodies().len(),3);assert_eq!(remap[id("unused")],None);
    assert_eq!(remap[id("exported")],None);assert_eq!(remap[0],Some(0));
    assert_eq!(vm::execute(&q,1000).unwrap().output,vec![Value::Int(7)]);
    assert!(q.instruction_count()<p.instruction_count());
    let q=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
    let result=vm::invoke_with_host(&q,remap[id("a")].unwrap(),&[Value::Int(2)],Limits::default(),&mut Vec::new(),&mut Deny).unwrap();
    assert_eq!(result,Value::Int(7));
    assert!(q.source_map().is_some());
    let (all,_)=link::retain(&p,&[id("unused"),id("exported")],limits).unwrap();
    assert!(std::ptr::eq(p.bodies(),all.bodies()));
    assert!(link::retain(&p,&[usize::MAX],limits).is_err());
    assert!(link::retain(&p,&[],VerifyLimits{instructions:1,..limits}).is_err());
}

#[test]
fn constant_propagation_respects_branch_joins_loops_and_faults(){
    use ogma::{bytecode::{Instruction,VerifyLimits,codec},optimizer::{self,ConstantPropagation},vm};
    let p=compile("fn choose(b:bool)->int {let mut x=1; if b {x=7;} else {x=7;} return x+1;} print(choose(true));print(choose(false));").unwrap();
    let limits=VerifyLimits::default();
    let q=optimizer::optimize(&p,&[&ConstantPropagation],limits).unwrap();
    let f=q.bodies().iter().find(|b|b.name=="choose").unwrap();
    assert!(matches!(f.code.iter().find(|l|matches!(l.instruction,Instruction::Binary(_))).unwrap().instruction,Instruction::Binary(_)));
    assert_eq!(f.code.iter().filter(|l|matches!(l.instruction,Instruction::Load(_))).count(),1);
    let opt=optimizer::optimize_default(&p,limits).unwrap();
    assert_eq!(vm::execute(&opt,1000).unwrap().output,vec![Value::Int(8),Value::Int(8)]);
    assert!(opt.instruction_count()<p.instruction_count());
    for src in [
        "fn f(b:bool)->int {let mut x=0;if b {x=1;} else {x=2;}return x;}print(f(true));print(f(false));",
        "let mut x=0;while x<8 {x=x+1;}print(x);",
        "let a=0;print(1/a);",
        "let a=9223372036854775807;print(a+1);",
        "fn f(b:bool)->float {let mut x=0.0;if b {x=-0.0;}return x;}print(f(true));print(f(false));",
    ]{
        let p=compile(src).unwrap();let q=optimizer::optimize_default(&p,limits).unwrap();
        let q=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
        let outcome=|p:&ogma::bytecode::Program|vm::execute(p,1000).map(|r|r.output.iter().map(ToString::to_string).collect::<Vec<_>>());
        assert_eq!(outcome(&p),outcome(&q),"{src}");
    }
}

#[test]
fn shared_host_arguments_are_metered_before_each_callback(){
    use ogma::{bytecode::{HostSignature,Type,Scalar},vm::{self,Limits,Session,host::Registry}};
    let source=format!("extern fn inspect(a:string[][])->int; let a=[\"{}\"]; let b=[a,a]; print(inspect(b)); print(inspect(b));","x".repeat(128));
    let p=compile(&source).unwrap();
    let mut calls=0;
    let mut host=Registry::new();
    host.register(HostSignature{name:"inspect".into(),params:vec![Type::array_of(Type::Array(Scalar::String)).unwrap()],result:Type::Int},|args|{
        calls+=1;
        let Value::Array(a)=&args[0]else{return Err("invalid argument".into());};
        assert_eq!((a.string_bytes(),a.logical_elements()),(256,4));
        Ok(Value::Int(42))
    }).unwrap();
    let mut out=Vec::new();
    let mut s=Session::new(&p,Limits{work:400,..Default::default()},&mut out,&mut host).unwrap();
    let e=s.run_slice(1000).unwrap_err();
    assert!(e.message.contains("work budget"));assert_eq!(s.metrics().host_calls,1);
    assert_eq!(s.run_slice(1000).unwrap_err(),e);drop(s);
    assert_eq!(out,vec![Value::Int(42)]);
    let mut out=Vec::new();
    vm::execute_with_host(&p,Limits::default(),&mut out,&mut host).unwrap();
    assert_eq!(out,vec![Value::Int(42),Value::Int(42)]);
    drop(host);assert_eq!(calls,3);
}

#[test]
fn dead_store_analysis_preserves_faults_calls_and_loop_carried_values(){
    use ogma::{bytecode::{codec,VerifyLimits,HostSignature,Type},optimizer::{self,DeadStores},vm::{self,Limits,host::Registry}};
    let source="extern fn tick()->int; fn f(n:int)->int {let ignored=tick();let mut x=n; x=2;let mut total=0;while x>0 {total=total+x;x=x-1;}return total;} print(f(42));";
    let p=ogma::compile_named("dead.ogm",source).unwrap();
    let limits=VerifyLimits::default();
    let q=optimizer::optimize(&p,&[&DeadStores],limits).unwrap();
    assert!(q.max_slots()<p.max_slots());
    let q=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
    let mut calls=0;let mut host=Registry::new();
    host.register(HostSignature{name:"tick".into(),params:vec![],result:Type::Int},|_|{calls+=1;Ok(Value::Int(999))}).unwrap();
    let mut out=Vec::new();
    vm::execute_with_host(&q,Limits::default(),&mut out,&mut host).unwrap();
    assert_eq!(out,vec![Value::Int(3)]);drop(host);assert_eq!(calls,1);
    for source in ["let dead=1/0; print(9);","fn f(b:bool)->int {let mut x=1;if b {x=2;}return x;}print(f(true));print(f(false));",
        "let mut x=0;while x<8 {x=x+1;}print(x);"]{
        let p=compile(source).unwrap();let q=optimizer::optimize(&p,&[&DeadStores],limits).unwrap();
        assert_eq!(vm::execute(&p,1000).map(|r|r.output),vm::execute(&q,1000).map(|r|r.output));
    }
    let p=compile("let unused=1;print(2);").unwrap();
    let q=optimizer::optimize(&p,&[&DeadStores],VerifyLimits{slots:0,..limits}).unwrap();
    assert_eq!(q.slot_count(),0);
}


#[test]
fn registry_preflight_is_transitive_exact_and_excludes_uninvoked_entry(){
    use ogma::{bytecode::{HostSignature,Type,Value},vm::{Limits,Progress,host::Registry}};
    let p=ogma::compile_named("capabilities.ogm","extern fn missing()->int; extern fn allowed(n:int)->int; fn helper()->int = missing(); fn good(n:int)->int = allowed(n); print(1); print(helper());").unwrap();
    let good=p.bodies().iter().position(|b|b.name=="good").unwrap();
    let mut host=Registry::new();let mut calls=0;
    host.register(HostSignature{name:"allowed".into(),params:vec![Type::Int],result:Type::Int},|args|{
        calls+=1;Ok(args[0].clone())
    }).unwrap();
    let mut out=Vec::new();
    let e=host.prepare(&p,Limits::default(),&mut out).err().unwrap();
    assert!(e.message.contains("missing"));assert!(e.message.contains("capabilities.ogm"));
    assert!(out.is_empty());
    let mut s=host.prepare_function(&p,good,&[Value::Int(42)],Limits::default(),&mut out).unwrap();
    assert_eq!(s.run_slice(100),Ok(Progress::Halted));assert_eq!(s.result(),Some(&Value::Int(42)));
    drop(s);assert!(out.is_empty());drop(host);assert_eq!(calls,1);
    let mut host=Registry::new();
    host.register(HostSignature{name:"missing".into(),params:vec![],result:Type::Bool},|_|Ok(Value::Bool(true))).unwrap();
    let e=host.prepare(&p,Limits::default(),&mut out).err().unwrap();
    assert!(e.message.contains("signature mismatch"));assert!(out.is_empty());
    let mut host=Registry::new();
    host.register(HostSignature{name:"missing".into(),params:vec![],result:Type::Int},|_|Ok(Value::Int(7))).unwrap();
    // Unused functions do not impose ambient requirements.
    let mut s=host.prepare(&p,Limits::default(),&mut out).unwrap();
    assert_eq!(s.run_slice(100),Ok(Progress::Halted));drop(s);
    assert_eq!(out,vec![Value::Int(1),Value::Int(7)]);
    assert!(host.prepare_function(&p,0,&[],Limits::default(),&mut out).is_err());
}

#[test]
fn slot_packing_reuses_disjoint_exact_types_and_preserves_loop_carried_values(){
    use ogma::{bytecode::{Instruction::*,Located,Program,VerifyLimits,codec,Op},optimizer::{self,SlotPacking},vm};
    use ogma::bytecode::Type;
    let limits=VerifyLimits::default();
    let loc=|instruction|Located{instruction,span:ogma::Span{start:0,end:0}};
    let p=Program::new(vec![
        Push(Value::Int(1)),Store(0),Load(0),Print,
        Push(Value::Int(2)),Store(1),Load(1),Print,
        Push(Value::Bool(true)),Store(2),Load(2),Print,Halt,
    ].into_iter().map(loc).collect(),3,limits).unwrap();
    assert_eq!(p.local_types(0).unwrap(),vec![Some(Type::Int),Some(Type::Int),Some(Type::Bool)]);
    let q=optimizer::optimize(&p,&[&SlotPacking],VerifyLimits{slots:2,..limits}).unwrap();
    assert_eq!(q.slot_count(),2);
    assert_eq!(q.instruction_count(),p.instruction_count());
    assert_eq!(vm::execute(&q,100).unwrap().output,vm::execute(&p,100).unwrap().output);
    // slot 0 lives across the backward edge while slot 1 is assigned later.
    let p=Program::new(vec![
        Push(Value::Int(0)),Store(0),Load(0),Push(Value::Int(3)),Binary(Op::Lt),JumpFalse(15),
        Push(Value::Int(7)),Store(1),Load(1),Print,
        Load(0),Push(Value::Int(1)),Binary(Op::Add),Store(0),Jump(2),
        Halt,
    ].into_iter().map(loc).collect(),2,limits).unwrap();
    let q=optimizer::optimize(&p,&[&SlotPacking],limits).unwrap();
    assert_eq!(q.slot_count(),2);
    assert_eq!(vm::execute(&q,100).unwrap().output,vec![Value::Int(7);3]);
    let p=compile("fn f(n:int)->int {let a=n+1;print(a);let b=n+2;print(b);return n;}print(f(4));").unwrap();
    let q=optimizer::optimize(&p,&[&SlotPacking],limits).unwrap();
    let body=q.bodies().iter().find(|b|b.name=="f").unwrap();
    assert_eq!(body.slots,2);
    let q=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
    assert_eq!(vm::execute(&q,100).unwrap().output,vec![Value::Int(5),Value::Int(6),Value::Int(4)]);
}

#[test]
fn compact_pipeline_removes_discarded_pure_values_without_suppressing_effects(){
    use ogma::{bytecode::{codec,VerifyLimits,HostSignature,Type},optimizer,vm::{self,Limits,host::Registry}};
    let source="extern fn tick()->int; let unused=123; let effect=tick(); let a=7; print(a);";
    let p=ogma::compile_named("compact.ogm",source).unwrap();
    let limits=VerifyLimits::default();
    let q=optimizer::optimize_compact(&p,limits).unwrap();
    assert!(q.instruction_count()<p.instruction_count());
    assert!(q.slot_count()<p.slot_count());
    let q=codec::decode(&codec::encode(&q).unwrap(),limits).unwrap();
    let mut calls=0;
    let mut host=Registry::new();
    host.register(HostSignature{name:"tick".into(),params:vec![],result:Type::Int},|_|{calls+=1;Ok(Value::Int(42))}).unwrap();
    for program in [&p,&q]{
        let mut out=Vec::new();
        vm::execute_with_host(program,Limits::default(),&mut out,&mut host).unwrap();
        assert_eq!(out,vec![Value::Int(7)]);
    }
    drop(host);assert_eq!(calls,2);
    for source in ["let dead=1/0; print(7);","let dead=[1][2];print(7);","let dead=9223372036854775807+1;print(7);"]{
        let p=ogma::compile_named("fault.ogm",source).unwrap();
        let q=optimizer::optimize_compact(&p,limits).unwrap();
        assert_eq!(vm::execute(&p,100).unwrap_err(),vm::execute(&q,100).unwrap_err());
    }
}

#[test]
fn scoped_link_bindings_keep_independent_import_names_and_types(){
    use ogma::{bytecode::{codec,link::{self,Library,Binding,ScopedBinding,Importer},VerifyLimits},vm};
    let limits=VerifyLimits::default();
    let main=ogma::compile_named("main.ogm","extern fn value(n:int)->int; extern fn from_lib(b:bool)->int; print(value(20)); print(from_lib(true));").unwrap();
    let lib=ogma::compile_named("lib.ogm","extern fn value(b:bool)->int; fn from_lib(b:bool)->int = value(b);").unwrap();
    let ints=ogma::compile_named("ints.ogm","fn f(n:int)->int = n+1;").unwrap();
    let bools=ogma::compile_named("bools.ogm","fn f(b:bool)->int {if b {return 42;} return 0;}").unwrap();
    let libraries=[Library{namespace:"lib",program:&lib},Library{namespace:"ints",program:&ints},Library{namespace:"bools",program:&bools}];
    let bind=|importer,import,library|ScopedBinding{importer,binding:Binding{import,library,function:1}};
    let bindings=[bind(Importer::Entry,"value",1),bind(Importer::Entry,"from_lib",0),bind(Importer::Library(0),"value",2)];
    let linked=link::link_scoped(&main,&libraries,&bindings,limits).unwrap();
    let bytes=codec::encode(&linked).unwrap();
    let q=codec::decode(&bytes,limits).unwrap();
    assert_eq!(vm::execute(&q,1000).unwrap().output,vec![Value::Int(21),Value::Int(42)]);
    assert!(link::reachability(&q,&[]).unwrap().hosts.is_empty());
    assert_eq!(codec::encode(&link::link_scoped(&main,&libraries,&bindings,limits).unwrap()).unwrap(),bytes);
    assert!(link::link_scoped(&main,&libraries,&[bind(Importer::Library(3),"value",1)],limits).is_err());
    assert!(link::link_scoped(&main,&libraries,&[bind(Importer::Entry,"value",1),bind(Importer::Entry,"value",1)],limits).is_err());
    assert!(link::link_scoped(&main,&libraries,&[bind(Importer::Entry,"missing",1)],limits).is_err());
    assert!(link::link_scoped(&main,&libraries,&[bind(Importer::Entry,"value",2)],limits).unwrap_err().message.contains("signature"));
    // A name binding in the entry must not grant a replacement in a library.
    let partial=link::link_scoped(&main,&libraries,&bindings[..2],limits).unwrap();
    assert_eq!(link::reachability(&partial,&[]).unwrap().hosts.len(),1);
    assert!(vm::execute(&partial,1000).is_err());
    assert!(link::link(&main,&libraries,&[Binding{import:"value",library:1,function:1}],limits).is_err());
}

#[test]
fn compiler_shares_declared_host_signatures_across_calls_and_bodies(){
    use ogma::{bytecode::{codec,Instruction,VerifyLimits,HostSignature,Type},vm::{self,Limits,host::Registry}};
    let p=compile("extern fn echo(n:int)->int; fn f(n:int)->int = echo(n); print(echo(1)); print(f(echo(2)));").unwrap();
    let calls:Vec<_>=p.bodies().iter().flat_map(|b|&b.code).filter_map(|l|match &l.instruction{
        Instruction::HostCall(sig)=>Some(sig),_=>None,
    }).collect();
    assert_eq!(calls.len(),3);
    assert!(calls.iter().all(|sig|std::sync::Arc::ptr_eq(calls[0],sig)));
    let q=codec::decode(&codec::encode(&p).unwrap(),VerifyLimits::default()).unwrap();
    let mut host=Registry::new();
    host.register(HostSignature{name:"echo".into(),params:vec![Type::Int],result:Type::Int},|args|Ok(args[0].clone())).unwrap();
    for program in [&p,&q]{
        let mut out=Vec::new();
        vm::execute_with_host(program,Limits::default(),&mut out,&mut host).unwrap();
        assert_eq!(out,vec![Value::Int(1),Value::Int(2)]);
    }
}

#[test]
fn sparse_ssa_constants_preserve_output_and_precise_runtime_faults(){
    use ogma::{bytecode::VerifyLimits,optimizer::{self,SsaConstants},vm};
    for src in [
        "let mut x=7;let mut n=0;while n<4 {x=x;n=n+1;}print(x);print(n);",
        "fn f(b:bool)->int {let mut x=0;if b {x=42;}else{x=42;}return x;}print(f(true));print(f(false));",
        "let a=0;let b=1/a;print(b);",
        "let a=9223372036854775807;let b=a+1;print(b);",
    ]{
        let p=ogma::compile_named("ssa.ogm",src).unwrap();
        let q=optimizer::optimize(&p,&[&SsaConstants],VerifyLimits::default()).unwrap();
        assert_eq!(p.instruction_count(),q.instruction_count());
        assert_eq!(vm::execute(&p,1000).map(|r|r.output),vm::execute(&q,1000).map(|r|r.output),"{src}");
    }
}
