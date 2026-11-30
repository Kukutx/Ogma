use std::{io::Write,process::{Command,Stdio,Output}};
fn invoke(bytes:&[u8],timeout:&str)->Output{
    invoke_mode(bytes,timeout,"exec-isolated")
}
fn invoke_mode(bytes:&[u8],timeout:&str,mode:&str)->Output{
    let mut child=Command::new(env!("CARGO_BIN_EXE_ogma"))
        .args([mode,"-",timeout])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    // The child may reject the input before reading it all.
    let _=child.stdin.take().unwrap().write_all(bytes);
    child.wait_with_output().unwrap()
}
fn artifact(source:&str)->Vec<u8>{
    ogma::bytecode::codec::encode(&ogma::compile_named("test.ogm",source).unwrap()).unwrap()
}
#[test]
fn separate_worker_accepts_verified_artifacts_and_rejects_bad_input(){
    let result=invoke(&artifact("print(42);"),"5000");
    assert!(result.status.success(),"{:?}",result);
    assert_eq!(String::from_utf8(result.stdout).unwrap().trim(),"42");
    let result=invoke(b"not bytecode","5000");
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("isolated worker failed"));
    let result=invoke(&artifact("print(1/0);"),"5000");
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains("test.ogm"));
    let result=invoke(&artifact("while true {}"),"1");
    assert!(!result.status.success());
    let stderr=String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("timed out")||stderr.contains("instruction budget"));
    assert!(!invoke(&artifact("print(1);"),"0").status.success());
}

#[test]
fn resource_limited_mode_is_explicit_and_never_silently_falls_back(){
    let result=invoke_mode(&artifact("print(42);"),"5000","exec-limited");
    #[cfg(target_os="linux")]
    {
        assert!(result.status.success(),"{:?}",result);
        assert_eq!(String::from_utf8(result.stdout).unwrap().trim(),"42");
        let bad=invoke_mode(b"not bytecode","5000","exec-limited");
        assert!(!bad.status.success());assert!(bad.stdout.is_empty());
    }
    #[cfg(not(target_os="linux"))]
    {
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("only on Linux"));
    }
}
