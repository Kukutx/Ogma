use std::{fs,path::PathBuf,process::{Command,Output}};
fn command(args:&[&str])->Output{Command::new(env!("CARGO_BIN_EXE_ogma")).args(args).output().unwrap()}
struct Directory(PathBuf);
impl Drop for Directory{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
#[test]
fn cli_links_independent_artifacts_and_never_replaces_existing_outputs(){
    let dir=Directory(std::env::temp_dir().join(format!("ogma-link-cli-{}",std::process::id())));
    fs::create_dir(&dir.0).unwrap();
    let paths:Vec<_>=["main.ogm","math.ogm","main.ogmb","math.ogmb","linked.ogmb","bad.ogmb"].iter().map(|n|dir.0.join(n)).collect();
    let p:Vec<_>=paths.iter().map(|p|p.to_str().unwrap()).collect();
    fs::write(p[0],"extern fn twice(n:int)->int; print(twice(21));").unwrap();
    fs::write(p[1],"print(999); fn twice(n:int)->int = n*2;").unwrap();
    for (src,out) in [(0,2),(1,3)]{
        let r=command(&["build",p[src],p[out]]);assert!(r.status.success(),"{:?}",r);
    }
    let args=["link",p[2],p[4],"--library","math",p[3],"--bind","twice","math","twice"];
    let result=command(&args);assert!(result.status.success(),"{:?}",result);
    let output=command(&["exec",p[4]]);
    assert!(output.status.success(),"{:?}",output);
    assert_eq!(String::from_utf8(output.stdout).unwrap().trim(),"42");
    let original=fs::read(p[4]).unwrap();
    assert!(!command(&args).status.success());assert_eq!(fs::read(p[4]).unwrap(),original);
    assert!(!command(&["link",p[2],p[5],"--library","math",p[3],"--bind","twice","math","missing"]).status.success());
    assert!(!paths[5].exists());
    assert!(!command(&["build",p[0],p[0]]).status.success());
    assert_eq!(fs::read_to_string(p[0]).unwrap(),"extern fn twice(n:int)->int; print(twice(21));");
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(),5);
}

#[test]
fn cli_scoped_link_resolves_distinct_imports_without_global_fallback(){
    let dir=Directory(std::env::temp_dir().join(format!("ogma-link-scoped-{}",std::process::id())));
    fs::create_dir(&dir.0).unwrap();
    let sources=[
        ("main","extern fn value(n:int)->int; extern fn from_lib(b:bool)->int; print(value(20)); print(from_lib(true));"),
        ("lib","extern fn value(b:bool)->int; fn from_lib(b:bool)->int = value(b);"),
        ("ints","fn f(n:int)->int = n+1;"),
        ("bools","fn f(b:bool)->int {if b {return 42;} return 0;}"),
    ];
    let mut artifacts=Vec::new();
    for (name,source) in sources{
        let input=dir.0.join(format!("{name}.ogm"));
        let output=dir.0.join(format!("{name}.ogmb"));
        fs::write(&input,source).unwrap();
        let r=command(&["build",input.to_str().unwrap(),output.to_str().unwrap()]);
        assert!(r.status.success(),"{:?}",r);
        artifacts.push(output);
    }
    let paths:Vec<_>=artifacts.iter().map(|p|p.to_str().unwrap()).collect();
    let out=dir.0.join("linked.ogmb");
    let out=out.to_str().unwrap();
    let args=["link",paths[0],out,"--library","lib",paths[1],"--library","ints",paths[2],"--library","bools",paths[3],
        "--bind-from","@entry","value","ints","f","--bind-from","@entry","from_lib","lib","from_lib",
        "--bind-from","lib","value","bools","f"];
    let result=command(&args);assert!(result.status.success(),"{:?}",result);
    let output=command(&["exec",out]);assert!(output.status.success(),"{:?}",output);
    assert_eq!(String::from_utf8(output.stdout).unwrap().lines().collect::<Vec<_>>(),["21","42"]);
    let bad=dir.0.join("bad.ogmb");let mut mixed=args.to_vec();mixed[2]=bad.to_str().unwrap();
    mixed.extend(["--bind","value","ints","f"]);
    assert!(!command(&mixed).status.success());assert!(!bad.exists());
    let mut unknown=args;unknown[2]=bad.to_str().unwrap();unknown[13]="missing";
    assert!(!command(&unknown).status.success());assert!(!bad.exists());
}

#[test]
fn invalid_link_metadata_fails_before_reading_any_artifact(){
    let missing=std::env::temp_dir().join(format!("ogma-link-missing-{}",std::process::id()));
    assert!(!missing.exists());
    let input=missing.to_str().unwrap();
    for (extra,expected) in [
        (vec!["--library","bad/name",input],"invalid library namespace"),
        (vec!["--bind","f","missing","f"],"unknown binding library"),
        (vec!["--library","lib",input,"--bind","bad/name","lib","f"],"invalid import binding name"),
        (vec!["--library","lib",input,"--bind","f","lib",""],"invalid binding function name"),
        (vec!["--library","lib",input,"--bind","f","lib","f","--bind","f","lib","g"],"duplicate import binding"),
        (vec!["--library","lib",input,"--bind-from","missing","f","lib","f"],"unknown binding importer"),
        (vec!["--library","lib",input,"--bind-from","@entry","f","lib","f","--bind-from","@entry","f","lib","g"],"duplicate import binding"),
    ]{
        let mut args=vec!["link",input,"output.ogmb"];args.extend(extra);
        let out=command(&args);
        assert_eq!(out.status.code(),Some(1));assert!(out.stdout.is_empty());
        let error=String::from_utf8_lossy(&out.stderr);
        assert!(error.contains(expected),"{expected}: {error}");
    }
    let out=command(&["link",input,"."]);
    assert_eq!(out.status.code(),Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("invalid output filename"));
}
