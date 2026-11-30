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
