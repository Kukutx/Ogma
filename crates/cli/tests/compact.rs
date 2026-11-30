use std::{fs,path::PathBuf,process::{Command,Output}};
use ogma::bytecode::{codec,VerifyLimits};
struct Directory(PathBuf);
impl Drop for Directory{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
fn run(args:&[&str])->Output{Command::new(env!("CARGO_BIN_EXE_ogma")).args(args).output().unwrap()}
#[test]
fn compact_build_is_explicit_and_produces_a_smaller_verified_artifact(){
    let dir=Directory(std::env::temp_dir().join(format!("ogma-compact-{}",std::process::id())));
    fs::create_dir(&dir.0).unwrap();
    let paths:Vec<_>=["main.ogm","plain.ogmb","compact.ogmb"].iter().map(|n|dir.0.join(n)).collect();
    let p:Vec<_>=paths.iter().map(|p|p.to_str().unwrap()).collect();
    fs::write(p[0],"let unused=123; let a=7; print(a);").unwrap();
    for (command,dest) in [("build",1),("build-compact",2)]{
        let r=run(&[command,p[0],p[dest]]);assert!(r.status.success(),"{:?}",r);
        let r=run(&["exec",p[dest]]);assert!(r.status.success(),"{:?}",r);
        assert_eq!(String::from_utf8(r.stdout).unwrap().trim(),"7");
    }
    let plain=codec::decode(&fs::read(p[1]).unwrap(),VerifyLimits::default()).unwrap();
    let compact=codec::decode(&fs::read(p[2]).unwrap(),VerifyLimits::default()).unwrap();
    assert!(compact.instruction_count()<plain.instruction_count());
    assert!(compact.slot_count()<plain.slot_count());
    assert!(compact.source_map().is_some());
    let bytes=fs::read(p[2]).unwrap();
    assert!(!run(&["build-compact",p[0],p[2]]).status.success());
    assert_eq!(fs::read(p[2]).unwrap(),bytes);
}
