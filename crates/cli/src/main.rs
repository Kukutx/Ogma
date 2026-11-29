use std::{io::{self, Read}, process::ExitCode};
use pycompiler::bytecode::{Backend, TextBackend, VerifyLimits, codec};
fn main()->ExitCode{
    match entry(){Ok(())=>ExitCode::SUCCESS,Err(e)=>{eprintln!("{e}");ExitCode::FAILURE}}
}
fn read(path:&str,max:usize)->Result<Vec<u8>,Box<dyn std::error::Error>>{
    let reader:Box<dyn Read>=if path=="-"{Box::new(io::stdin())}else{Box::new(std::fs::File::open(path)?)};
    let mut bytes=Vec::new();reader.take((max+1) as u64).read_to_end(&mut bytes)?;
    if bytes.len()>max{return Err("input size limit exceeded".into());}Ok(bytes)
}
fn entry()->Result<(),Box<dyn std::error::Error>>{
    let args:Vec<String>=std::env::args().skip(1).collect();
    let command=args.first().ok_or("usage: pycompiler <check|emit|run|build|build-opt|exec> <file|-> [fuel|output]")?.as_str();
    let path=args.get(1).ok_or("missing input path")?;
    if args.len()>3{return Err("unexpected argument".into());}
    if command=="exec"{
        let fuel=args.get(2).map(|s|s.parse::<u64>()).transpose()?.unwrap_or(1_000_000);
        let program=codec::decode(&read(path,codec::MAX_MODULE_BYTES)?,VerifyLimits::default())?;
        for value in pycompiler::vm::execute(&program,fuel)?.output{println!("{value}");}
        return Ok(());
    }
    if !matches!(command,"check"|"emit"|"run"|"build"|"build-opt"){return Err("unknown command".into());}
    let bytes=read(path,pycompiler::MAX_SOURCE_BYTES)?;
    let source=std::str::from_utf8(&bytes)?;
    let program=if command=="build-opt"{pycompiler::compile_optimized(source)?}else{pycompiler::compile(source)?};
    match command{
        "check" if args.len()==2=>println!("OK"),
        "emit" if args.len()==2=>print!("{}",TextBackend.emit(&program)?),
        "run"=>{let fuel=args.get(2).map(|s|s.parse::<u64>()).transpose()?.unwrap_or(1_000_000);for value in pycompiler::vm::execute(&program,fuel)?.output{println!("{value}");}},
        "build"|"build-opt"=>{let output=args.get(2).ok_or("missing output module path")?;let artifact=codec::encode(&program)?;
            // Avoid overwriting an existing file, including the input source.
            use std::io::Write;
            std::fs::OpenOptions::new().write(true).create_new(true).open(output)?.write_all(&artifact)?;
        },
        _=>return Err("unexpected argument".into()),
    }
    Ok(())
}
