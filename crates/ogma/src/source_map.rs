//! Deterministic disjoint source ranges for linked bytecode.
//! Offsets are bytes, not Unicode character or terminal display columns.
use crate::{Diagnostic,Span};

#[derive(Debug,Clone)]
struct File{name:String,start:usize,end:usize,lines:Vec<usize>}
#[derive(Debug,Clone,Default)]
pub struct SourceMap{files:Vec<File>,next:usize}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Location<'a>{
    pub source:&'a str,
    pub span:Span,
    pub line:usize,
    pub byte_column:usize,
}
impl SourceMap{
    pub(crate) fn add(&mut self,name:&str,source:&str)->Result<usize,Diagnostic>{
        let start=self.next;
        let end=start.checked_add(source.len()).filter(|n|*n<=u32::MAX as usize)
            .ok_or_else(||Diagnostic::new(Span{start:0,end:0},"source map offset limit exceeded"))?;
        let next=end.checked_add(1).ok_or_else(||Diagnostic::new(Span{start:0,end:0},"source map offset limit exceeded"))?;
        let mut lines=vec![0];
        lines.extend(source.bytes().enumerate().filter_map(|(i,b)|(b==b'\n').then_some(i+1)));
        self.files.push(File{name:name.into(),start,end,lines});self.next=next;
        Ok(start)
    }
    /// EOF belongs to its own file. A span crossing source boundaries is invalid.
    pub fn locate(&self,span:Span)->Option<Location<'_>>{
        if span.start>span.end{return None;}
        let index=self.files.partition_point(|f|f.start<=span.start).checked_sub(1)?;
        let file=&self.files[index];
        if span.end>file.end{return None;}
        let local=Span{start:span.start-file.start,end:span.end-file.start};
        let line=file.lines.partition_point(|offset|*offset<=local.start);
        Some(Location{source:&file.name,span:local,line,byte_column:local.start-file.lines[line-1]+1})
    }
    /// Attach the source location while retaining the global bytecode span.
    pub fn annotate(&self,diagnostic:Diagnostic)->Diagnostic{
        match self.locate(diagnostic.span){
            Some(loc)=>Diagnostic::new(diagnostic.span,format!("{}:{}:{}: {}",loc.source,loc.line,loc.byte_column,diagnostic.message)),
            None=>diagnostic,
        }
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
    }
}
