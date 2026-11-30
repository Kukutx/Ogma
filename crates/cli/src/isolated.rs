//! Process-lifetime isolation for the host-free verified-bytecode CLI.
//! Optional Linux worker resource caps use util-linux prlimit; no unsafe code.
//! Neither mode is a filesystem/network sandbox.
use std::{io::{self,Read,Write},process::{Child,Command,Stdio},thread,time::{Duration,Instant}};
const STDOUT_LIMIT:usize=16*1024*1024;
const STDERR_LIMIT:usize=64*1024;
type Error=Box<dyn std::error::Error>;
struct Worker(Child);
impl Drop for Worker{
    fn drop(&mut self){
        // A successful try_wait has already reaped the process; kill on
        // such a handle is harmless. Every early error takes this path.
        if !matches!(self.0.try_wait(),Ok(Some(_))){
            let _=self.0.kill();
            let _=self.0.wait();
        }
    }
}
fn drain(pipe:impl Read,limit:usize)->io::Result<Vec<u8>>{
    let mut result=Vec::new();
    pipe.take((limit+1) as u64).read_to_end(&mut result)?;
    Ok(result)
}
#[derive(Clone,Copy)]
pub enum Mode{Portable,Limited}
#[cfg(target_os="linux")]
fn limited_command(executable:&std::path::Path)->Command{
    // Use the system binary, not a command selected through PATH. The
    // limits have equal soft/hard ceilings, so the worker cannot raise them.
    let mut command=Command::new("/usr/bin/prlimit");
    command.args(["--as=536870912:536870912","--cpu=5:5","--core=0:0","--fsize=0:0","--nofile=64:64","--"]);
    command.arg(executable);
    command
}
fn worker_command(mode:Mode)->Result<Command,Error>{
    let executable=std::env::current_exe()?;
    match mode{
        Mode::Portable=>Ok(Command::new(executable)),
        Mode::Limited=>{
            #[cfg(target_os="linux")]
            {
                if !std::path::Path::new("/usr/bin/prlimit").is_file(){return Err("Linux resource-limited mode requires /usr/bin/prlimit".into());}
                Ok(limited_command(&executable))
            }
            #[cfg(not(target_os="linux"))]
            {Err("OS resource-limited execution is supported only on Linux".into())}
        }
    }
}
pub fn execute(artifact:Vec<u8>,timeout_ms:u64,mode:Mode)->Result<Vec<u8>,Error>{
    if !(1..=60_000).contains(&timeout_ms){return Err("worker timeout must be 1..=60000 ms".into());}
    let start=Instant::now();
    // Only the current executable is launched, with fixed host-free arguments.
    // The parent passes bytes rather than a path that could change.
    let mut child=Worker(worker_command(mode)?
        .args(["exec","-"]).env_clear()
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?);
    let mut stdin=child.0.stdin.take().ok_or("missing worker stdin")?;
    let stdout=child.0.stdout.take().ok_or("missing worker stdout")?;
    let stderr=child.0.stderr.take().ok_or("missing worker stderr")?;
    // Drain both pipes concurrently and cap each independently. No shell is
    // involved and an over-limit reader closes its pipe instead of accumulating.
    let writer=thread::Builder::new().name("ogma-input".into()).spawn(move||stdin.write_all(&artifact))?;
    let out=thread::Builder::new().name("ogma-output".into()).spawn(move||drain(stdout,STDOUT_LIMIT))?;
    let err=thread::Builder::new().name("ogma-error".into()).spawn(move||drain(stderr,STDERR_LIMIT))?;
    let timeout=Duration::from_millis(timeout_ms);
    let status=loop{
        if start.elapsed()>=timeout{
            let _=child.0.kill();
            child.0.wait()?;
            // Closing the only child ends all pipe operations.
            let _=writer.join();let _=out.join();let _=err.join();
            return Err("isolated worker timed out".into());
        }
        if let Some(status)=child.0.try_wait()?{break status;}
        thread::sleep(Duration::from_millis(1));
    };
    let written=writer.join().map_err(|_|"worker input thread panicked")?;
    let output=out.join().map_err(|_|"worker output thread panicked")??;
    let errors=err.join().map_err(|_|"worker error thread panicked")??;
    if output.len()>STDOUT_LIMIT||errors.len()>STDERR_LIMIT{return Err("isolated worker output limit exceeded".into());}
    if !status.success(){
        return Err(format!("isolated worker failed ({status}): {}",String::from_utf8_lossy(&errors).trim()).into());
    }
    written?;
    Ok(output)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[cfg(target_os="linux")]
    #[test]fn system_wrapper_installs_hard_and_soft_limits(){
        let output=limited_command(std::path::Path::new("/bin/cat")).arg("/proc/self/limits").env_clear().output().unwrap();
        assert!(output.status.success(),"{:?}",output);
        let text=String::from_utf8(output.stdout).unwrap();
        for (prefix,expected) in [
            ("Max address space","536870912"),("Max cpu time","5"),
            ("Max core file size","0"),("Max file size","0"),("Max open files","64")
        ]{
            let line=text.lines().find(|line|line.starts_with(prefix)).unwrap();
            let mut fields=line[prefix.len()..].split_whitespace();
            assert_eq!(fields.next(),Some(expected),"{line}");
            assert_eq!(fields.next(),Some(expected),"{line}");
        }
    }
    #[test]fn capture_is_bounded_even_for_unending_input(){
        let bytes=drain(io::repeat(7),64).unwrap();
        assert_eq!(bytes,vec![7;65]);
    }
}
