use pycompiler::{compile, run, parser::Value};
#[test]
fn legacy_program_and_promotion() {
    let result = run("{int x; float y; float c; float d; x = 1; y = 3.14; c = x + y; d = x + y + c; print(d);}", 1000).unwrap();
    let Value::Float(v) = result.output[0] else { panic!("expected float") };
    assert!((v - 8.28).abs() < 1e-10);
}
#[test]
fn precedence_scopes_and_loops() {
    let result = run("let x = 2 + 3 * 4; {let x = 'é'; print(x);} while x > 10 {x = x - 1;} if x == 10 {print(x);} else {print(0);}", 1000).unwrap();
    assert_eq!(result.output, vec![Value::Char('é'), Value::Int(10)]);
}
#[test]
fn short_circuit() {
    let result = run("print(false && (1 / 0 == 0)); print(true || (1 / 0 == 0));", 100).unwrap();
    assert_eq!(result.output, vec![Value::Bool(false), Value::Bool(true)]);
}
#[test]
fn rejects_bad_sources() {
    for s in ["int x; x = true;", "print(unknown);", "let x;", "int x; int x;", "if 1 {print(0);}", "int x; @", "{int x;", "print(1.);"] {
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
    let err = pycompiler::vm::execute_with_limits(&program, pycompiler::vm::Limits { output_values: 2, ..Default::default() }).unwrap_err();
    assert!(err.message.contains("output limit"));
    let p = compile("let x = 1; print(x);").unwrap();
    assert!(pycompiler::vm::execute_with_limits(&p, pycompiler::vm::Limits { slots: 0, ..Default::default() }).is_err());
}
