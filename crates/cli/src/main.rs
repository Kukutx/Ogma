use std::{io::{self, Read}, process::ExitCode};
use pycompiler::bytecode::{Backend, TextBackend};
fn main() -> ExitCode {
    if let Err(e) = entry() { eprintln!("{e}"); ExitCode::FAILURE } else { ExitCode::SUCCESS }
}
fn entry() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or("usage: pycompiler <check|emit|run> <file|-> [fuel]")?;
    let path = args.next().ok_or("missing source path")?;
    let fuel = match args.next() { Some(v) if command == "run" => v.parse::<u64>()?, Some(_) => return Err("unexpected argument".into()), None => 1_000_000 };
    if args.next().is_some() { return Err("unexpected argument".into()); }
    let reader: Box<dyn Read> = if path == "-" { Box::new(io::stdin()) } else { Box::new(std::fs::File::open(path)?) };
    let mut source = String::new();
    reader.take((pycompiler::MAX_SOURCE_BYTES + 1) as u64).read_to_string(&mut source)?;
    let program = pycompiler::compile(&source)?;
    match command.as_str() {
        "check" => println!("OK"),
        "emit" => print!("{}", TextBackend.emit(&program)?),
        "run" => for value in pycompiler::vm::execute(&program, fuel)?.output { println!("{value}"); },
        _ => return Err("unknown command: use check, emit or run".into()),
    }
    Ok(())
}
