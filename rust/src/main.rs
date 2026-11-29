use std::{io::{self, Read}, process::ExitCode};
fn main() -> ExitCode {
    if let Err(e) = entry() { eprintln!("{e}"); ExitCode::FAILURE } else { ExitCode::SUCCESS }
}
fn entry() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or("usage: pycompiler <check|emit|run> <file|-> [fuel]")?;
    let path = args.next().ok_or("missing source path")?;
    let fuel = match args.next() { Some(v) if command == "run" => v.parse::<u64>()?, Some(_) => return Err("unexpected argument".into()), None => 1_000_000 };
    if args.next().is_some() { return Err("unexpected argument".into()); }
    let source = if path == "-" { let mut s = String::new(); io::stdin().read_to_string(&mut s)?; s } else { std::fs::read_to_string(path)? };
    let program = pycompiler::compile(&source)?;
    match command.as_str() {
        "check" => println!("OK"),
        "emit" => for (i, inst) in program.instructions().iter().enumerate() { println!("{i:04} {:?} @ {}..{}", inst.instruction, inst.span.start, inst.span.end); },
        "run" => for value in pycompiler::vm::execute(&program, fuel)?.output { println!("{value}"); },
        _ => return Err("unknown command: use check, emit or run".into()),
    }
    Ok(())
}
