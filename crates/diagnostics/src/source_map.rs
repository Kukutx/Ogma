//! Bounded, deterministic source metadata shared by compiler, VM and codec.
//! Line/column offsets are bytes, not Unicode character or terminal widths.
use crate::{Diagnostic,Span};
use std::sync::Arc;
pub const MAX_MAP_BYTES:usize=24*1024*1024;
const MAX_FILES:usize=4097;
const MAX_NAME:usize=4096;
fn error(s:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},s)}
#[derive(Debug,Clone)]
struct File{name:Arc<str>,start:usize,end:usize,lines:Arc<[u32]>}
#[derive(Debug,Clone,Default)]
pub struct SourceMap{files:Arc<Vec<File>>,next:usize,bytes:usize}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Location<'a>{
    pub source:&'a str,
    pub span:Span,
    pub line:usize,
    pub byte_column:usize,
}
impl SourceMap{
    fn geometry(&self,name:&str,len:usize,count:usize)->Result<(usize,usize,usize),Diagnostic>{
        if self.files.len()>=MAX_FILES||name.is_empty()||name.len()>MAX_NAME||name.chars().any(char::is_control){
            return Err(error("invalid source map file metadata"));
        }
        let end=self.next.checked_add(len).filter(|n|*n<=u32::MAX as usize).ok_or_else(||error("source map offset limit exceeded"))?;
        let next=end.checked_add(1).ok_or_else(||error("source map offset limit exceeded"))?;
        let bytes=count.checked_mul(4).and_then(|n|n.checked_add(12+name.len()))
            .and_then(|n|n.checked_add(self.bytes)).filter(|n|*n<=MAX_MAP_BYTES-4)
            .ok_or_else(||error("source map size limit exceeded"))?;
        if count==0||count-1>len{return Err(error("invalid source map line count"));}
        Ok((end,next,bytes))
    }
    fn append(&mut self,name:&str,len:usize,lines:Vec<u32>)->Result<usize,Diagnostic>{
        let (end,next,bytes)=self.geometry(name,len,lines.len())?;
        if lines.first()!=Some(&0)||lines.last().is_none_or(|n|*n as usize>len)||
            lines.windows(2).any(|p|p[0]>=p[1]){return Err(error("invalid source map line offsets"));}
        let start=self.next;
        Arc::make_mut(&mut self.files).push(File{name:name.into(),start,end,lines:lines.into()});
        self.next=next;self.bytes=bytes;Ok(start)
    }
    pub fn add(&mut self,name:&str,source:&str)->Result<usize,Diagnostic>{
        // Reject metadata/offset errors before scanning any source.
        self.geometry(name,source.len(),1)?;
        let max_lines=(MAX_MAP_BYTES-4-self.bytes-12-name.len())/4;
        // Stop counting as soon as the remaining line-table allowance
        // is exceeded; do not scan the rest of an inadmissible source.
        let count=source.bytes().filter(|b|*b==b'\n').take(max_lines).count()+1;
        self.geometry(name,source.len(),count)?;
        let mut lines=Vec::with_capacity(count);lines.push(0);
        lines.extend(source.bytes().enumerate().filter_map(|(i,b)|(b==b'\n').then_some((i+1) as u32)));
        self.append(name,source.len(),lines)
    }
    /// Append another validated map without reconstructing the source text.
    /// Returned offset relocates every span in the appended map. Preflight
    /// all limits before modifying either storage or accounting.
    pub fn append_map(&mut self,other:&Self)->Result<usize,Diagnostic>{
        let offset=self.next;
        if other.files.is_empty(){return Ok(offset);}
        let count=self.files.len().checked_add(other.files.len()).filter(|n|*n<=MAX_FILES)
            .ok_or_else(||error("source map file count exceeded"))?;
        let bytes=self.bytes.checked_add(other.bytes).filter(|n|*n<=MAX_MAP_BYTES-4)
            .ok_or_else(||error("source map size limit exceeded"))?;
        let next=offset.checked_add(other.next).filter(|n|n-1<=u32::MAX as usize)
            .ok_or_else(||error("source map offset limit exceeded"))?;
        let files=Arc::make_mut(&mut self.files);
        files.reserve(count-files.len());
        files.extend(other.files.iter().map(|f|File{name:f.name.clone(),start:f.start+offset,end:f.end+offset,lines:f.lines.clone()}));
        self.next=next;self.bytes=bytes;Ok(offset)
    }
    fn covering_file(&self,span:Span)->Option<&File>{
        if span.start>span.end{return None;}
        let index=self.files.partition_point(|f|f.start<=span.start).checked_sub(1)?;
        let file=&self.files[index];
        (span.end<=file.end).then_some(file)
    }
    /// Validate coverage without looking up line or column information.
    /// EOF belongs to its own file; cross-file spans are invalid.
    pub fn covers(&self,span:Span)->bool{self.covering_file(span).is_some()}
    /// EOF belongs to its own file. Cross-file spans are invalid.
    pub fn locate(&self,span:Span)->Option<Location<'_>>{
        let file=self.covering_file(span)?;
        let local=Span{start:span.start-file.start,end:span.end-file.start};
        let line=file.lines.partition_point(|offset|(*offset as usize)<=local.start);
        Some(Location{source:&file.name,span:local,line,byte_column:local.start-file.lines[line-1] as usize+1})
    }
    /// Identical immutable backing; mutation of either clone uses copy-on-write.
    pub fn shares_storage(&self,other:&Self)->bool{Arc::ptr_eq(&self.files,&other.files)}
    pub fn annotate(&self,diagnostic:Diagnostic)->Diagnostic{
        match self.locate(diagnostic.span){
            Some(loc)=>Diagnostic::new(diagnostic.span,format!("{}:{}:{}: {}",loc.source,loc.line,loc.byte_column,diagnostic.message)),
            None=>diagnostic,
        }
    }
    /// Little-endian file count, then name length/name, source length,
    /// line count and strictly increasing u32 line starts for each file.
    pub fn encoded_len(&self)->Result<usize,Diagnostic>{
        if self.files.is_empty(){return Err(error("empty source map"));}
        Ok(4+self.bytes)
    }
    pub fn encode(&self)->Result<Vec<u8>,Diagnostic>{
        let mut out=Vec::with_capacity(self.encoded_len()?);
        self.encode_into(&mut out)?;
        Ok(out)
    }
    /// Append the validated encoding without a separate serialized copy.
    /// Invalid metadata or insufficient representable capacity leaves out unchanged.
    pub fn encode_into(&self,out:&mut Vec<u8>)->Result<(),Diagnostic>{
        let size=self.encoded_len()?;
        out.try_reserve(size).map_err(|_|error("source map output capacity exceeded"))?;
        let put=|out:&mut Vec<u8>,n:usize|out.extend_from_slice(&(n as u32).to_le_bytes());
        put(out,self.files.len());
        for f in self.files.iter(){
            put(out,f.name.len());out.extend_from_slice(f.name.as_bytes());
            put(out,f.end-f.start);put(out,f.lines.len());
            for line in f.lines.iter(){out.extend_from_slice(&line.to_le_bytes());}
        }
        Ok(())
    }
    pub fn decode(mut bytes:&[u8])->Result<Self,Diagnostic>{
        if bytes.len()>MAX_MAP_BYTES{return Err(error("source map size limit exceeded"));}
        fn take<'a>(bytes:&mut &'a[u8],n:usize)->Result<&'a[u8],Diagnostic>{
            if n>bytes.len(){return Err(error("truncated source map"));}
            let (head,tail)=bytes.split_at(n);*bytes=tail;Ok(head)
        }
        fn word(bytes:&mut &[u8])->Result<usize,Diagnostic>{
            Ok(u32::from_le_bytes(take(bytes,4)?.try_into().unwrap()) as usize)
        }
        let count=word(&mut bytes)?;
        if !(1..=MAX_FILES).contains(&count){return Err(error("invalid source map file count"));}
        let mut map=Self::default();
        for _ in 0..count{
            let n=word(&mut bytes)?;
            if n==0||n>MAX_NAME{return Err(error("invalid source map name length"));}
            let name=std::str::from_utf8(take(&mut bytes,n)?).map_err(|_|error("invalid source map UTF-8"))?;
            let len=word(&mut bytes)?;let count=word(&mut bytes)?;
            map.geometry(name,len,count)?;
            let raw=take(&mut bytes,count.checked_mul(4).ok_or_else(||error("source map line count overflow"))?)?;
            let lines=raw.chunks_exact(4).map(|p|u32::from_le_bytes(p.try_into().unwrap())).collect();
            map.append(name,len,lines)?;
        }
        if !bytes.is_empty(){return Err(error("trailing source map bytes"));}
        Ok(map)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn eof_empty_sources_and_utf8_columns(){
        let mut map=SourceMap::default();
        assert_eq!(map.add("main","é\n"),Ok(0));
        assert_eq!(map.add("empty",""),Ok(4));
        assert_eq!(map.add("lib","abc"),Ok(5));
        assert_eq!(map.locate(Span{start:3,end:3}),Some(Location{source:"main",span:Span{start:3,end:3},line:2,byte_column:1}));
        assert_eq!(map.locate(Span{start:4,end:4}).unwrap().source,"empty");
        assert_eq!(map.locate(Span{start:2,end:2}).unwrap().byte_column,3);
        assert!(map.locate(Span{start:3,end:5}).is_none());
        assert!(map.locate(Span{start:9,end:9}).is_none());
        let bytes=map.encode().unwrap();
        let decoded=SourceMap::decode(&bytes).unwrap();
        assert_eq!(decoded.encode().unwrap(),bytes);
        for n in 0..bytes.len(){assert!(SourceMap::decode(&bytes[..n]).is_err());}
        let mut extra=bytes.clone();extra.push(0);assert!(SourceMap::decode(&extra).is_err());
    }
    #[test]fn coverage_agrees_with_location_at_all_small_span_boundaries(){
        let mut map=SourceMap::default();
        for (name,source) in [("a","é\n"),("empty",""),("b","x\ny")]{map.add(name,source).unwrap();}
        for start in 0..12{
            for end in 0..12{
                let span=Span{start,end};
                assert_eq!(map.covers(span),map.locate(span).is_some());
            }
        }
        let empty=SourceMap::default();
        assert!(!empty.covers(Span{start:0,end:0}));
    }
    #[test]fn append_relocates_and_preserves_original_maps(){
        let mut a=SourceMap::default();a.add("a","x\n").unwrap();
        let mut b=SourceMap::default();b.add("b","é\n").unwrap();b.add("empty","").unwrap();
        let old=a.clone();let offset=a.append_map(&b).unwrap();
        assert_eq!(offset,3);
        assert_eq!(a.locate(Span{start:offset+3,end:offset+3}).unwrap().line,2);
        assert_eq!(a.locate(Span{start:offset+4,end:offset+4}).unwrap().source,"empty");
        assert!(old.locate(Span{start:offset,end:offset}).is_none());
        assert_eq!(b.locate(Span{start:0,end:2}).unwrap().source,"b");
        assert_eq!(SourceMap::decode(&a.encode().unwrap()).unwrap().encode().unwrap(),a.encode().unwrap());
        // Construct a huge virtual span without allocating its source bytes.
        let mut huge=SourceMap::default();huge.append("huge",u32::MAX as usize-1,vec![0]).unwrap();
        let before=huge.encode().unwrap();assert!(huge.append_map(&b).is_err());assert_eq!(huge.encode().unwrap(),before);
    }
    #[test]fn relocation_and_copy_on_write_share_immutable_file_payloads(){
        let mut source=SourceMap::default();
        source.add("many",&"x\n".repeat(100_000)).unwrap();
        let original=source.clone();
        source.add("next","").unwrap();
        assert!(!source.shares_storage(&original));
        assert!(Arc::ptr_eq(&source.files[0].lines,&original.files[0].lines));
        assert!(Arc::ptr_eq(&source.files[0].name,&original.files[0].name));
        let mut target=SourceMap::default();
        target.add("prefix","abc").unwrap();
        assert_eq!(target.append_map(&source),Ok(4));
        assert!(Arc::ptr_eq(&target.files[1].lines,&source.files[0].lines));
        assert_eq!(target.locate(Span{start:6,end:6}).unwrap().line,2);
        let encoded=target.encode().unwrap();
        assert_eq!(target.encoded_len(),Ok(encoded.len()));
        let mut out=vec![42];target.encode_into(&mut out).unwrap();
        assert_eq!(&out[1..],encoded.as_slice());
        let before=out.clone();assert!(SourceMap::default().encode_into(&mut out).is_err());
        assert_eq!(out,before);
    }
    #[test]fn invalid_line_tables_are_rejected(){
        let mut m=SourceMap::default();m.add("a","x\ny").unwrap();
        let bytes=m.encode().unwrap();
        let mut bad=bytes.clone();let n=bad.len();bad[n-4..].copy_from_slice(&0u32.to_le_bytes());
        assert!(SourceMap::decode(&bad).is_err());
        let mut bad=bytes;bad[n-4..].copy_from_slice(&4u32.to_le_bytes());
        assert!(SourceMap::decode(&bad).is_err());
        assert!(m.add("bad\nname","").is_err());
    }
}
