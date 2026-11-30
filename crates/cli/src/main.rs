use std::{io::{self, Read, Write}, process::ExitCode};
mod isolated;
mod publish;
mod linking;
use ogma::bytecode::{Backend, TextBackend, VerifyLimits, codec};
fn main()->ExitCode{
    match entry(){Ok(())=>ExitCode::SUCCESS,Err(e)=>{let _=writeln!(io::stderr().lock(),"{e}");ExitCode::FAILURE}}
}
fn read(path:&str,max:usize)->Result<Vec<u8>,Box<dyn std::error::Error>>{
    let reader:Box<dyn Read>=if path=="-"{Box::new(io::stdin())}else{Box::new(std::fs::File::open(path)?)};
    let mut bytes=Vec::new();reader.take((max+1) as u64).read_to_end(&mut bytes)?;
    if bytes.len()>max{return Err("input size limit exceeded".into());}Ok(bytes)
}
struct DirectoryResolver{root:std::path::PathBuf}
impl ogma::modules::ModuleResolver for DirectoryResolver{
    fn load(&mut self,name:&str)->Result<String,String>{
        let path=self.root.join(format!("{name}.ogm"));
        // Canonical containment prevents symlinks from escaping the project directory.
        let path=path.canonicalize().map_err(|e|e.to_string())?;
        if !path.starts_with(&self.root){return Err("module outside project directory".into());}
        let p=path.to_str().ok_or("non-UTF8 module path")?;
        String::from_utf8(read(p,ogma::MAX_SOURCE_BYTES).map_err(|e|e.to_string())?).map_err(|e|e.to_string())
    }
}
fn entry()->Result<(),Box<dyn std::error::Error>>{
    // args() panics on non-Unicode native arguments. The current CLI
    // accepts UTF-8 filenames/options only; report unsupported input.
    let args:Vec<String>=std::env::args_os().skip(1).map(|arg|
        arg.into_string().map_err(|_|"non-UTF8 command argument")
    ).collect::<Result<_,_>>()?;
    let command=args.first().ok_or("usage: ogma <check|emit|run|build|build-opt|build-compact|exec|exec-isolated|exec-limited> <file|-> [fuel|output|timeout-ms]; ogma link <entry> <output> [--library NAME FILE] [--bind IMPORT NAME FUNCTION | --bind-from FROM IMPORT NAME FUNCTION]")?.as_str();
    if command=="link"{return linking::run(&args[1..]);}
    let path=args.get(1).ok_or("missing input path")?;
    if args.len()>3{return Err("unexpected argument".into());}
    if matches!(command,"exec-isolated"|"exec-limited"){
        let mode=if command=="exec-limited"{isolated::Mode::Limited}else{isolated::Mode::Portable};
        let timeout=args.get(2).map(|s|s.parse::<u64>()).transpose()?.unwrap_or(5000);
        let artifact=read(path,codec::MAX_MODULE_BYTES)?;
        let output=isolated::execute(artifact,timeout,mode)?;
        io::stdout().lock().write_all(&output)?;
        return Ok(());
    }
    if command=="exec"{
        let fuel=args.get(2).map(|s|s.parse::<u64>()).transpose()?.unwrap_or(1_000_000);
        let program=codec::decode(&read(path,codec::MAX_MODULE_BYTES)?,VerifyLimits::default())?;
        let mut stdout=io::stdout().lock();
        for value in ogma::vm::execute(&program,fuel).map_err(|e|match program.source_map(){Some(map)=>map.annotate(e),None=>e})?.output{writeln!(stdout,"{value}")?;}
        return Ok(());
    }
    if !matches!(command,"check"|"emit"|"run"|"build"|"build-opt"|"build-compact"){return Err("unknown command".into());}
    let bytes=read(path,ogma::MAX_SOURCE_BYTES)?;
    let source=std::str::from_utf8(&bytes)?;
    let (program,sources)=if path=="-"{
        let p=ogma::compile_named("<stdin>",source)?;
        let map=p.source_map().cloned();(p,map)
    }else{
        let absolute=std::path::Path::new(path).canonicalize()?;
        let root=absolute.parent().ok_or("missing source directory")?.to_owned();
        // Store a portable logical filename, not the machine-specific absolute path.
        let name=std::path::Path::new(path).file_name().and_then(|n|n.to_str()).ok_or("invalid source filename")?;
        let (program,map)=ogma::modules::compile_with_sources(name,source,&mut DirectoryResolver{root},Default::default())?;
        (program,Some(map))
    };
    let annotate=|e:ogma::Diagnostic|match &sources{Some(map)=>map.annotate(e),None=>e};
    let program=match command{
        "build-opt"=>ogma::optimizer::optimize_default(&program,VerifyLimits::default()).map_err(annotate)?,
        "build-compact"=>ogma::optimizer::optimize_compact(&program,VerifyLimits::default()).map_err(annotate)?,
        _=>program,
    };
    match command{
        "check" if args.len()==2=>writeln!(io::stdout().lock(),"OK")?,
        "emit" if args.len()==2=>io::stdout().lock().write_all(TextBackend.emit(&program)?.as_bytes())?,
        "run"=>{
            let fuel=args.get(2).map(|s|s.parse::<u64>()).transpose()?.unwrap_or(1_000_000);
            let result=ogma::vm::execute(&program,fuel).map_err(annotate)?;
            let mut stdout=io::stdout().lock();
            for value in result.output{writeln!(stdout,"{value}")?;}
        },
        "build"|"build-opt"|"build-compact"=>{let output=args.get(2).ok_or("missing output module path")?;let artifact=codec::encode(&program)?;
            publish::new_file(std::path::Path::new(output),&artifact)?;
        },
        _=>return Err("unexpected argument".into()),
    }
    Ok(())
}
