use std::{io::{self, Read, Write}, path::Path, process::ExitCode};
mod isolated;
mod publish;
mod linking;
use ogma::bytecode::{Backend, TextBackend, VerifyLimits, codec};
fn main()->ExitCode{
    match entry(){Ok(())=>ExitCode::SUCCESS,Err(e)=>{let _=writeln!(io::stderr().lock(),"{e}");ExitCode::FAILURE}}
}
type Error=Box<dyn std::error::Error>;
fn read_bounded(reader:impl Read,max:usize)->Result<Vec<u8>,Error>{
    let mut bytes=Vec::new();reader.take((max+1) as u64).read_to_end(&mut bytes)?;
    if bytes.len()>max{return Err("input size limit exceeded".into());}Ok(bytes)
}
fn read_path(path:&Path,max:usize)->Result<Vec<u8>,Error>{
    read_bounded(std::fs::File::open(path)?,max)
}
fn read(path:&str,max:usize)->Result<Vec<u8>,Error>{
    if path=="-"{read_bounded(io::stdin().lock(),max)}else{read_path(Path::new(path),max)}
}
struct DirectoryResolver{root:std::path::PathBuf}
impl ogma::modules::ModuleResolver for DirectoryResolver{
    fn load(&mut self,name:&str)->Result<String,String>{
        let path=self.root.join(format!("{name}.ogm"));
        // Canonical containment prevents symlinks from escaping the project directory.
        let path=path.canonicalize().map_err(|e|e.to_string())?;
        if !path.starts_with(&self.root){return Err("module outside project directory".into());}
        String::from_utf8(read_path(&path,ogma::MAX_SOURCE_BYTES).map_err(|e|e.to_string())?).map_err(|e|e.to_string())
    }
}
#[derive(Clone,Copy)]
enum Optimization{None,Default,Compact}
#[derive(Clone,Copy)]
enum Invocation<'a>{
    Check,Emit,Run(u64),Build{output:&'a str,optimization:Optimization},
    Exec(u64),Isolated{mode:isolated::Mode,timeout:u64},
}
fn parse_invocation<'a>(command:&str,args:&'a[String])->Result<(Invocation<'a>,&'a str),Error>{
    let path=args.first().ok_or("missing input path")?.as_str();
    if args.len()>2{return Err("unexpected argument".into());}
    let argument=args.get(1).map(String::as_str);
    let fuel=||->Result<u64,Error>{Ok(argument.map(str::parse::<u64>).transpose()?.unwrap_or(1_000_000))};
    let invocation=match command{
        "check"|"emit"=>{
            if argument.is_some(){return Err("unexpected argument".into());}
            if command=="check"{Invocation::Check}else{Invocation::Emit}
        }
        "run"=>Invocation::Run(fuel()?),
        "exec"=>Invocation::Exec(fuel()?),
        "build"|"build-opt"|"build-compact"=>{
            let output=argument.ok_or("missing output module path")?;
            if Path::new(output).file_name().is_none(){return Err("invalid output filename".into());}
            let optimization=match command{"build-opt"=>Optimization::Default,"build-compact"=>Optimization::Compact,_=>Optimization::None};
            Invocation::Build{output,optimization}
        }
        "exec-isolated"|"exec-limited"=>{
            let timeout=argument.map(str::parse::<u64>).transpose()?.unwrap_or(5000);
            if !(1..=60_000).contains(&timeout){return Err("worker timeout must be 1..=60000 ms".into());}
            let mode=if command=="exec-limited"{isolated::Mode::Limited}else{isolated::Mode::Portable};
            Invocation::Isolated{mode,timeout}
        }
        _=>return Err("unknown command".into()),
    };
    Ok((invocation,path))
}
fn entry()->Result<(),Error>{
    // args() panics on non-Unicode native arguments. The current CLI
    // accepts UTF-8 filenames/options only; report unsupported input.
    let args:Vec<String>=std::env::args_os().skip(1).map(|arg|
        arg.into_string().map_err(|_|"non-UTF8 command argument")
    ).collect::<Result<_,_>>()?;
    let command=args.first().ok_or("usage: ogma <check|emit|run|build|build-opt|build-compact|exec|exec-isolated|exec-limited> <file|-> [fuel|output|timeout-ms]; ogma link <entry> <output> [--library NAME FILE] [--bind IMPORT NAME FUNCTION | --bind-from FROM IMPORT NAME FUNCTION]")?.as_str();
    if command=="link"{return linking::run(&args[1..]);}
    // Validate shape, numeric limits and required output before opening
    // any input (especially a stdin that might block indefinitely).
    let (invocation,path)=parse_invocation(command,&args[1..])?;
    match invocation{
        Invocation::Isolated{mode,timeout}=>{
            let artifact=read(path,codec::MAX_MODULE_BYTES)?;
            let output=isolated::execute(artifact,timeout,mode)?;
            io::stdout().lock().write_all(&output)?;
            return Ok(());
        }
        Invocation::Exec(fuel)=>{
            let program=codec::decode(&read(path,codec::MAX_MODULE_BYTES)?,VerifyLimits::default())?;
            let result=ogma::vm::execute(&program,fuel).map_err(|e|match program.source_map(){Some(map)=>map.annotate(e),None=>e})?;
            let mut stdout=io::stdout().lock();
            for value in result.output{writeln!(stdout,"{value}")?;}
            return Ok(());
        }
        _=>{}
    }
    // Resolve the entry path before reading it, and derive imports from
    // that same canonical path. This avoids reading through one symlink
    // target and then choosing an import root from a different target.
    // It is not a sandbox against concurrent replacement of directories.
    let absolute=if path=="-"{None}else{Some(Path::new(path).canonicalize()?)};
    let bytes=match &absolute{
        Some(p)=>read_path(p,ogma::MAX_SOURCE_BYTES)?,
        None=>read(path,ogma::MAX_SOURCE_BYTES)?,
    };
    let source=std::str::from_utf8(&bytes)?;
    let (program,sources)=if let Some(absolute)=absolute{
        let root=absolute.parent().ok_or("missing source directory")?.to_owned();
        // Store a portable logical filename, not the machine-specific absolute path.
        let name=Path::new(path).file_name().and_then(|n|n.to_str()).ok_or("invalid source filename")?;
        let (program,map)=ogma::modules::compile_with_sources(name,source,&mut DirectoryResolver{root},Default::default())?;
        (program,Some(map))
    }else{
        let p=ogma::compile_named("<stdin>",source)?;
        let map=p.source_map().cloned();(p,map)
    };
    let annotate=|e:ogma::Diagnostic|match &sources{Some(map)=>map.annotate(e),None=>e};
    match invocation{
        Invocation::Check=>writeln!(io::stdout().lock(),"OK")?,
        Invocation::Emit=>io::stdout().lock().write_all(TextBackend.emit(&program)?.as_bytes())?,
        Invocation::Run(fuel)=>{
            let result=ogma::vm::execute(&program,fuel).map_err(annotate)?;
            let mut stdout=io::stdout().lock();
            for value in result.output{writeln!(stdout,"{value}")?;}
        }
        Invocation::Build{output,optimization}=>{
            let program=match optimization{
                Optimization::Default=>ogma::optimizer::optimize_default(&program,VerifyLimits::default()).map_err(annotate)?,
                Optimization::Compact=>ogma::optimizer::optimize_compact(&program,VerifyLimits::default()).map_err(annotate)?,
                Optimization::None=>program,
            };
            let artifact=codec::encode(&program)?;
            publish::new_file(Path::new(output),&artifact)?;
        }
        Invocation::Exec(_)|Invocation::Isolated{..}=>unreachable!("artifact command already handled"),
    }
    Ok(())
}
