//! Shared basic-block graph for verifier and optimization passes.
use crate::{Instruction,Located,Diagnostic,Span};
#[derive(Debug,Clone)]
pub struct Block{pub start:usize,pub end:usize,pub successors:[Option<usize>;2]}
#[derive(Debug,Clone)]
pub struct Graph{blocks:Vec<Block>,block_at:Vec<usize>}
impl Graph{
    pub fn build(code:&[Located])->Result<Self,Diagnostic>{
        use Instruction::*;
        if code.is_empty(){return Err(Diagnostic::new(Span{start:0,end:0},"empty control flow"));}
        let mut leaders=vec![false;code.len()];leaders[0]=true;
        for (i,loc) in code.iter().enumerate(){
            match &loc.instruction{
                Jump(t)|JumpFalse(t)=>{
                    *leaders.get_mut(*t).ok_or_else(||Diagnostic::new(loc.span,"invalid jump target"))?=true;
                    if i+1<code.len(){leaders[i+1]=true;}
                }
                Halt|Return|Trap=>{if i+1<code.len(){leaders[i+1]=true;}}
                _=>{}
            }
        }
        let starts:Vec<_>=leaders.iter().enumerate().filter_map(|(i,b)|b.then_some(i)).collect();
        let mut blocks=Vec::with_capacity(starts.len());let mut block_at=vec![0;code.len()];
        for (id,&start) in starts.iter().enumerate(){
            let end=starts.get(id+1).copied().unwrap_or(code.len());
            block_at[start..end].fill(id);
            let successors=match &code[end-1].instruction{
                Jump(t)=>[Some(*t),None],
                JumpFalse(t)=>[Some(*t),Some(end)],
                Halt|Return|Trap=>[None,None],
                _=>[Some(end),None],
            };
            blocks.push(Block{start,end,successors});
        }
        Ok(Self{blocks,block_at})
    }
    pub fn blocks(&self)->&[Block]{&self.blocks}
    pub fn block_at(&self,pc:usize)->Option<usize>{self.block_at.get(pc).copied()}
    /// Reachability rejects fallthrough past the end only when reachable.
    pub fn reachable(&self)->Result<Vec<bool>,Diagnostic>{
        let mut seen=vec![false;self.blocks.len()];let mut queue=vec![0];seen[0]=true;
        while let Some(id)=queue.pop(){
            for pc in self.blocks[id].successors.into_iter().flatten(){
                let next=self.block_at(pc).ok_or_else(||Diagnostic::new(Span{start:0,end:0},"control flow falls off program"))?;
                if !seen[next]{seen[next]=true;queue.push(next);}
            }
        }
        Ok(seen)
    }
}
