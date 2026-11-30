//! Native CLI boundary regressions.
#[cfg(unix)]
#[test]
fn non_utf8_arguments_report_a_normal_error(){
    use std::{ffi::OsString,os::unix::ffi::OsStringExt,process::Command};
    let result=Command::new(env!("CARGO_BIN_EXE_ogma"))
        .arg("check").arg(OsString::from_vec(vec![0xff])).output().unwrap();
    assert_eq!(result.status.code(),Some(1));
    let err=String::from_utf8_lossy(&result.stderr);
    assert!(err.contains("non-UTF8 command argument"),"{err}");
    assert!(!err.contains("panicked"),"{err}");
}
#[cfg(unix)]
#[test]
fn closed_stdout_is_reported_without_panicking(){
    use std::{io::Write,process::{Command,Stdio}};
    // Use a large output so it cannot fit in a pipe before the parent
    // closes the read end. The program itself stays within VM budgets.
    let mut child=Command::new(env!("CARGO_BIN_EXE_ogma"))
        .args(["run","-"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().unwrap();
    drop(child.stdout.take());
    let mut input=child.stdin.take().unwrap();
    input.write_all(b"for i in 0..10000 { print(i); }").unwrap();
    drop(input);
    let result=child.wait_with_output().unwrap();
    assert_eq!(result.status.code(),Some(1));
    let err=String::from_utf8_lossy(&result.stderr);
    assert!(!err.is_empty());
    assert!(!err.contains("panicked"),"{err}");
}

#[test]
fn invalid_invocations_fail_before_opening_input(){
    use std::process::Command;
    let missing=std::env::temp_dir().join(format!("ogma-missing-input-{}",std::process::id()));
    assert!(!missing.exists());
    for (command,arg,expected) in [
        ("check",Some("extra"),"unexpected argument"),
        ("emit",Some("extra"),"unexpected argument"),
        ("build",None,"missing output module path"),
        ("build-opt",Some("."),"invalid output filename"),
        ("run",Some("not-a-number"),"invalid digit"),
        ("exec",Some("not-a-number"),"invalid digit"),
        ("exec-isolated",Some("0"),"worker timeout"),
        ("exec-limited",Some("60001"),"worker timeout"),
    ]{
        let mut cmd=Command::new(env!("CARGO_BIN_EXE_ogma"));
        cmd.arg(command).arg(&missing);if let Some(arg)=arg{cmd.arg(arg);}
        let out=cmd.output().unwrap();
        assert_eq!(out.status.code(),Some(1));assert!(out.stdout.is_empty());
        let err=String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(expected),"{command}: {err}");
    }
}
