//! Publish complete artifacts without replacing an existing destination.
//! A same-directory hard link makes publication atomic on supporting filesystems.
use std::{fs::{self,File,OpenOptions},io::{self,Write},path::{Path,PathBuf},sync::atomic::{AtomicU64,Ordering}};
static NEXT:AtomicU64=AtomicU64::new(0);
struct Temporary{file:Option<File>,path:PathBuf}
impl Drop for Temporary{
    fn drop(&mut self){
        drop(self.file.take());
        let _=fs::remove_file(&self.path);
    }
}
fn stage(parent:&Path)->io::Result<Temporary>{
    for _ in 0..128{
        let id=NEXT.fetch_add(1,Ordering::Relaxed);
        let path=parent.join(format!(".ogma-stage-{}-{id}",std::process::id()));
        match OpenOptions::new().write(true).create_new(true).open(&path){
            Ok(file)=>return Ok(Temporary{file:Some(file),path}),
            Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>continue,
            Err(e)=>return Err(e),
        }
    }
    Err(io::Error::new(io::ErrorKind::AlreadyExists,"artifact staging names exhausted"))
}
pub fn new_file(destination:&Path,bytes:&[u8])->io::Result<()>{
    if destination.file_name().is_none(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"invalid output filename"));}
    let parent=destination.parent().filter(|p|!p.as_os_str().is_empty()).unwrap_or_else(||Path::new("."));
    let mut temporary=stage(parent)?;
    let mut file=temporary.file.take().expect("new staging file");
    // On a failed write the File closes before Temporary removes the stage.
    file.write_all(bytes)?;file.sync_all()?;drop(file);
    // Fails without replacing an existing file or symlink. No rename fallback.
    fs::hard_link(&temporary.path,destination)?;
    // The guard removes the temporary name on success or error.
    Ok(())
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn competing_publishers_never_replace_or_leave_partial_output(){
        let dir=std::env::temp_dir().join(format!("ogma-publish-{}-{}",std::process::id(),NEXT.fetch_add(1,Ordering::Relaxed)));
        fs::create_dir(&dir).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup{fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
        let _cleanup=Cleanup(dir.clone());
        let path=dir.join("module.ogmb");
        let a=vec![1;128*1024];let b=vec![2;128*1024];
        let (x,y)=std::thread::scope(|s|{
            let x=s.spawn(||new_file(&path,&a));let y=s.spawn(||new_file(&path,&b));
            (x.join().unwrap(),y.join().unwrap())
        });
        assert_ne!(x.is_ok(),y.is_ok());
        let expected=if x.is_ok(){a}else{b};
        assert_eq!(fs::read(&path).unwrap(),expected);
        assert!(new_file(&path,b"invalid").is_err());
        assert_eq!(fs::read(&path).unwrap(),expected);
        assert_eq!(fs::read_dir(&dir).unwrap().count(),1);
    }
}
