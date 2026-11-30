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


/// Reachable control-flow dominance, indexed by basic-block ID rather than PC.
/// Entry and unreachable blocks have no immediate dominator. A reachable
/// block dominates itself; unreachable blocks have no dominance relation.
#[derive(Debug,Clone)]
pub struct Dominance{
    rpo:Vec<usize>,
    parent:Vec<Option<usize>>,
    intervals:Vec<Option<(usize,usize)>>,
}
impl Dominance{
    pub fn reverse_postorder(&self)->&[usize]{&self.rpo}
    pub fn immediate_dominator(&self,block:usize)->Option<usize>{self.parent.get(block).copied().flatten()}
    pub fn dominates(&self,a:usize,b:usize)->bool{
        match (self.intervals.get(a).copied().flatten(),self.intervals.get(b).copied().flatten()){
            (Some((a0,a1)),Some((b0,b1)))=>a0<=b0&&b1<=a1,
            _=>false,
        }
    }
}
const MAX_DOMINANCE_BLOCKS:usize=1_000_000;
const MAX_DOMINANCE_WORK:usize=16*1024*1024;
fn dominance_error(message:&str)->Diagnostic{Diagnostic::new(Span{start:0,end:0},message)}
fn charge(work:&mut usize)->Result<(),Diagnostic>{
    *work=work.checked_sub(1).ok_or_else(||dominance_error("dominance work limit exceeded"))?;
    Ok(())
}
impl Graph{
    /// Iterative DFS and reverse-postorder immediate-dominator fixed point.
    /// No recursion or quadratic bit matrix; the worklist and predecessor
    /// lists are bounded by graph size. Path intersection work is capped.
    pub fn dominance(&self)->Result<Dominance,Diagnostic>{
        self.dominance_with_budget(MAX_DOMINANCE_WORK)
    }
    pub fn dominance_with_budget(&self,mut budget:usize)->Result<Dominance,Diagnostic>{
        self.dominance_with_remaining(&mut budget)
    }
    /// Charge actual analysis work to the caller's remaining allowance.
    pub fn dominance_with_remaining(&self,remaining:&mut usize)->Result<Dominance,Diagnostic>{
        let allowance=(*remaining).min(MAX_DOMINANCE_WORK);
        let mut work=allowance;
        let result=self.dominance_impl(&mut work);
        *remaining-=allowance-work;
        result
    }
    fn dominance_impl(&self,work:&mut usize)->Result<Dominance,Diagnostic>{
        let n=self.blocks.len();
        if n>MAX_DOMINANCE_BLOCKS{return Err(dominance_error("dominance block limit exceeded"));}
        // Account for block-indexed arrays, including unreachable blocks,
        // before allocating them.
        *work=work.checked_sub(n).ok_or_else(||dominance_error("dominance work limit exceeded"))?;
        let mut seen=vec![false;n];
        let mut rpo=Vec::new();
        let mut pending=vec![(0usize,0usize)];
        seen[0]=true;
        let mut predecessors=vec![Vec::<usize>::new();n];
        while let Some((id,edge))=pending.pop(){
            charge(work)?;
            if edge==2{rpo.push(id);continue;}
            pending.push((id,edge+1));
            if let Some(pc)=self.blocks[id].successors[edge]{
                let target=self.block_at(pc).ok_or_else(||dominance_error("control flow falls off program"))?;
                // Each node has at most two edges, which may coincide.
                if edge==0||self.blocks[id].successors[0]!=Some(pc){predecessors[target].push(id);}
                if !seen[target]{seen[target]=true;pending.push((target,0));}
            }
        }
        rpo.reverse();
        let mut rank=vec![usize::MAX;n];
        for (i,&id) in rpo.iter().enumerate(){rank[id]=i;}
        let mut parent:Vec<Option<usize>>=vec![None;n];parent[0]=Some(0);
        loop{
            let mut changed=false;
            for &id in rpo.iter().skip(1){
                charge(work)?;
                let mut candidate:Option<usize>=None;
                for &pred in &predecessors[id]{
                    charge(work)?;
                    if parent[pred].is_none(){continue;}
                    candidate=Some(match candidate{
                        None=>pred,
                        Some(mut a)=>{
                            let mut b=pred;
                            while a!=b{
                                charge(work)?;
                                if rank[a]>rank[b]{a=parent[a].ok_or_else(||dominance_error("invalid dominance ancestor"))?;}
                                else{b=parent[b].ok_or_else(||dominance_error("invalid dominance ancestor"))?;}
                            }
                            a
                        }
                    });
                }
                if candidate.is_some()&&candidate!=parent[id]{parent[id]=candidate;changed=true;}
            }
            if !changed{break;}
        }
        // Number the dominator tree with entry/exit intervals. Queries are
        // then O(1), including arbitrary block IDs and unreachable blocks.
        let mut children=vec![Vec::<usize>::new();n];
        for &id in rpo.iter().skip(1){
            let p=parent[id].ok_or_else(||dominance_error("missing immediate dominator"))?;
            children[p].push(id);
        }
        parent[0]=None;
        let mut intervals=vec![None;n];
        let mut stack=vec![(0usize,false)];
        let mut tick=0usize;
        while let Some((id,leaving))=stack.pop(){
            charge(work)?;
            if leaving{
                let (start,_)=intervals[id].ok_or_else(||dominance_error("missing dominance interval"))?;
                intervals[id]=Some((start,tick));tick+=1;
            }else{
                intervals[id]=Some((tick,tick));tick+=1;
                stack.push((id,true));
                for &child in children[id].iter().rev(){stack.push((child,false));}
            }
        }
        Ok(Dominance{rpo,parent,intervals})
    }
}
/// Sparse dominance frontiers indexed by basic-block ID. Entries are sorted
/// and unique. A frontier identifies where control-flow definitions may
/// need to merge, including a loop header in its own frontier.
#[derive(Debug,Clone)]
pub struct Frontiers{
    entries:Vec<Vec<usize>>,
    reachable:Vec<bool>,
}
const MAX_FRONTIER_ENTRIES:usize=2*1024*1024;
impl Frontiers{
    /// None denotes an invalid or unreachable block, not an empty frontier.
    pub fn frontier(&self,block:usize)->Option<&[usize]>{
        if !self.reachable.get(block).copied().unwrap_or(false){return None;}
        Some(&self.entries[block])
    }
    /// Unpruned iterated dominance frontier for a set of definition blocks.
    /// The output is a deterministic set of candidate phi-placement blocks.
    /// The caller still needs liveness and SSA value renaming.
    pub fn iterated(&self,definitions:&[usize])->Result<Vec<usize>,Diagnostic>{
        self.iterated_with_budget(definitions,MAX_DOMINANCE_WORK)
    }
    pub fn iterated_with_budget(&self,definitions:&[usize],mut budget:usize)->Result<Vec<usize>,Diagnostic>{
        self.iterated_with_remaining(definitions,&mut budget)
    }
    /// Consume the caller's shared allowance, including dense block-index
    /// initialization and result enumeration. Empty seeds need no work.
    pub fn iterated_with_remaining(&self,definitions:&[usize],remaining:&mut usize)->Result<Vec<usize>,Diagnostic>{
        if definitions.is_empty(){return Ok(Vec::new());}
        let allowance=(*remaining).min(MAX_DOMINANCE_WORK);
        let mut work=allowance;
        let result=self.iterated_impl(definitions,&mut work);
        *remaining-=allowance-work;
        result
    }
    fn iterated_impl(&self,definitions:&[usize],work:&mut usize)->Result<Vec<usize>,Diagnostic>{
        *work=work.checked_sub(self.entries.len()).ok_or_else(||dominance_error("iterated frontier work limit exceeded"))?;
        let mut scheduled=vec![false;self.entries.len()];
        let mut placed=vec![false;self.entries.len()];
        let mut pending=Vec::new();
        for &id in definitions{
            charge(work)?;
            if self.frontier(id).is_none(){return Err(dominance_error("invalid frontier definition block"));}
            if !scheduled[id]{scheduled[id]=true;pending.push(id);}
        }
        while let Some(id)=pending.pop(){
            charge(work)?;
            for &target in &self.entries[id]{
                charge(work)?;
                placed[target]=true;
                if !scheduled[target]{scheduled[target]=true;pending.push(target);}
            }
        }
        Ok(placed.into_iter().enumerate().filter_map(|(id,yes)|yes.then_some(id)).collect())
    }
}
impl Graph{
    /// Compute frontiers from this graph's own dominator tree. Both
    /// phases consume one shared allowance.
    pub fn dominance_frontiers(&self)->Result<Frontiers,Diagnostic>{
        self.dominance_frontiers_with_budget(MAX_DOMINANCE_WORK)
    }
    pub fn dominance_frontiers_with_budget(&self,budget:usize)->Result<Frontiers,Diagnostic>{
        self.dominance_and_frontiers(budget).map(|(_,f)|f)
    }
    /// Return both analyses without repeating the dominator fixed point.
    pub fn dominance_and_frontiers(&self,mut budget:usize)->Result<(Dominance,Frontiers),Diagnostic>{
        self.dominance_and_frontiers_with_remaining(&mut budget)
    }
    /// Return dominance and frontiers using one shared remaining allowance.
    /// No phase can reset the work already consumed by another.
    pub fn dominance_and_frontiers_with_remaining(&self,remaining:&mut usize)->Result<(Dominance,Frontiers),Diagnostic>{
        let allowance=(*remaining).min(MAX_DOMINANCE_WORK);
        let mut work=allowance;
        let result=(||{
            let d=self.dominance_impl(&mut work)?;
            self.frontiers_impl(d,&mut work)
        })();
        *remaining-=allowance-work;
        result
    }
    fn frontiers_impl(&self,d:Dominance,work:&mut usize)->Result<(Dominance,Frontiers),Diagnostic>{
        let n=self.blocks.len();
        *work=work.checked_sub(n).ok_or_else(||dominance_error("frontier work limit exceeded"))?;
        let mut incoming=vec![Vec::<usize>::new();n];
        let mut reachable=vec![false;n];
        for &id in d.reverse_postorder(){
            reachable[id]=true;
            for (edge,pc) in self.blocks[id].successors.iter().copied().enumerate(){
                charge(work)?;
                if let Some(pc)=pc{
                    let target=self.block_at(pc).ok_or_else(||dominance_error("invalid frontier successor"))?;
                    if edge==0||self.blocks[id].successors[0]!=Some(pc){incoming[target].push(id);}
                }
            }
        }
        let mut entries=vec![Vec::<usize>::new();n];
        let mut total=0usize;
        // Visit targets by block ID, so appending produces sorted sets.
        // Walk from each reachable predecessor towards idom(target). Entry
        // has no idom; a back edge to entry must also produce its frontier.
        for (target,preds) in incoming.iter().enumerate(){
            charge(work)?;
            let stop=d.immediate_dominator(target);
            for &pred in preds{
                let mut runner=Some(pred);
                while runner!=stop{
                    charge(work)?;
                    let id=runner.ok_or_else(||dominance_error("invalid frontier ancestor"))?;
                    // If the target was already added on a previous walk,
                    // that walk covered all remaining ancestors as well.
                    if entries[id].last()==Some(&target){break;}
                    if total==MAX_FRONTIER_ENTRIES{return Err(dominance_error("frontier entry limit exceeded"));}
                    entries[id].push(target);total+=1;
                    runner=d.immediate_dominator(id);
                }
            }
        }
        Ok((d,Frontiers{entries,reachable}))
    }
}
#[cfg(test)]
mod dominance_tests{
    use super::*;
    use crate::Value;
    fn graph(ops:Vec<Instruction>)->Graph{
        Graph::build(&ops.into_iter().map(|instruction|Located{instruction,span:Span{start:0,end:0}}).collect::<Vec<_>>()).unwrap()
    }
    #[test]fn diamond_loop_and_unreachable_blocks(){
        use Instruction::*;
        let g=graph(vec![Push(Value::Bool(true)),JumpFalse(3),Jump(4),Jump(4),
            Push(Value::Bool(true)),JumpFalse(7),Jump(4),Halt,Halt]);
        let d=g.dominance().unwrap();
        let id=|pc|g.block_at(pc).unwrap();
        for pc in [2,3,4]{assert_eq!(d.immediate_dominator(id(pc)),Some(id(0)));}
        for pc in [6,7]{assert_eq!(d.immediate_dominator(id(pc)),Some(id(4)));}
        assert!(d.dominates(id(4),id(6)));assert!(!d.dominates(id(2),id(4)));
        assert!(!d.dominates(id(8),id(8)));assert!(!d.dominates(usize::MAX,id(0)));
        assert_eq!(d.immediate_dominator(id(8)),None);
        assert_eq!(d.reverse_postorder().len(),6);
        assert!(g.dominance_with_budget(1).is_err());
        let f=g.dominance_frontiers().unwrap();
        assert_eq!(f.frontier(id(2)),Some(&[id(4)][..]));
        assert_eq!(f.frontier(id(3)),Some(&[id(4)][..]));
        assert_eq!(f.frontier(id(4)),Some(&[id(4)][..]));
        assert_eq!(f.frontier(id(6)),Some(&[id(4)][..]));
        assert_eq!(f.frontier(id(8)),None);
        assert_eq!(f.iterated(&[id(2),id(2)]).unwrap(),vec![id(4)]);
        assert!(f.iterated(&[id(8)]).is_err());
        assert!(f.iterated_with_budget(&[id(2)],1).is_err());
        assert!(g.dominance_frontiers_with_budget(1).is_err());
    }
    #[test]fn iterative_dominance_agrees_with_path_removal_model(){
        use Instruction::*;
        let mut seed=1u64;
        for _ in 0..256{
            // Each block has two possible edges. Fallthrough is an edge to
            // the next block; the final block is a terminal sink.
            let mut code=Vec::new();
            for i in 0..15{
                seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let target=((seed>>32)%16) as usize;
                code.push(Push(Value::Bool(true)));code.push(JumpFalse(2*target));
                assert_eq!(code.len(),2*(i+1));
            }
            code.push(Halt);
            let g=graph(code);let d=g.dominance().unwrap();
            let reachable=g.reachable().unwrap();
            let f=g.dominance_frontiers().unwrap();
            for a in 0..g.blocks().len(){
                if !reachable[a]{assert_eq!(f.frontier(a),None);continue;}
                let expected:Vec<_>=(0..g.blocks().len()).filter(|&b|{
                    reachable[b]&&!(a!=b&&d.dominates(a,b))&&
                    g.blocks().iter().enumerate().any(|(pred,block)|
                        d.dominates(a,pred)&&block.successors.into_iter().flatten().any(|pc|g.block_at(pc)==Some(b)))
                }).collect();
                assert_eq!(f.frontier(a).unwrap(),expected);
            }
            for a in 0..g.blocks().len(){
                // In a reference walk that excludes a, b is dominated by
                // a exactly when b was reachable but cannot still be reached.
                let mut visited=vec![false;g.blocks().len()];
                let mut todo=Vec::new();
                if a!=0{visited[0]=true;todo.push(0);}
                while let Some(id)=todo.pop(){
                    for pc in g.blocks()[id].successors.into_iter().flatten(){
                        let next=g.block_at(pc).unwrap();
                        if next!=a&&!visited[next]{visited[next]=true;todo.push(next);}
                    }
                }
                for b in 0..visited.len(){assert_eq!(d.dominates(a,b),reachable[b]&&!visited[b]);}
            }
        }
    }
    #[test]fn iterated_frontier_handles_entry_backedges_and_transitive_merges(){
        use Instruction::*;
        let g=graph(vec![Push(Value::Bool(true)),JumpFalse(3),Jump(0),Halt]);
        let f=g.dominance_frontiers().unwrap();
        assert_eq!(f.frontier(0),Some(&[0][..]));
        assert_eq!(f.iterated(&[1]).unwrap(),vec![0]);
        // A definition in the inner branch reaches the inner merge and
        // subsequently the outer merge through its newly placed candidate.
        let g=graph(vec![Push(Value::Bool(true)),JumpFalse(8),
            Push(Value::Bool(true)),JumpFalse(5),Jump(6),Jump(6),Jump(9),
            Halt,Jump(9),Halt]);
        let f=g.dominance_frontiers().unwrap();let id=|pc|g.block_at(pc).unwrap();
        assert_eq!(f.iterated(&[id(4)]).unwrap(),vec![id(6),id(9)]);
    }
    #[test]fn long_chains_do_not_use_the_native_stack(){
        use Instruction::*;
        let mut code:Vec<_>=(1..50_000).map(Jump).collect();code.push(Halt);
        let g=graph(code);let d=g.dominance().unwrap();
        assert_eq!(d.reverse_postorder().len(),50_000);
        assert_eq!(d.immediate_dominator(49_999),Some(49_998));
        assert!(d.dominates(0,49_999));assert!(!d.dominates(49_999,0));
    }
}

#[cfg(test)]
mod shared_budget_tests{
    use super::*;
    #[test]fn iterated_frontier_charges_dense_state_and_consumes_shared_work(){
        let span=Span{start:0,end:0};
        let code:Vec<_>=(1..4096).map(Instruction::Jump).chain(core::iter::once(Instruction::Halt))
            .map(|instruction|Located{instruction,span}).collect();
        let graph=Graph::build(&code).unwrap();
        let f=graph.dominance_frontiers().unwrap();
        let mut none=0;
        assert_eq!(f.iterated_with_remaining(&[],&mut none).unwrap(),Vec::<usize>::new());
        let mut short=4095;
        assert!(f.iterated_with_remaining(&[0],&mut short).is_err());
        assert_eq!(short,4095); // no allocation or traversal admitted
        let mut exact=4098; // indexed state + one seed + one worklist removal
        assert!(f.iterated_with_remaining(&[0],&mut exact).unwrap().is_empty());
        assert_eq!(exact,0);
        let mut one_short=4097;
        assert!(f.iterated_with_remaining(&[0],&mut one_short).is_err());
        assert_eq!(one_short,0);
        let mut shared=8196;
        for id in [0,4095]{assert!(f.iterated_with_remaining(&[id],&mut shared).unwrap().is_empty());}
        assert_eq!(shared,0);
        assert!(f.iterated_with_remaining(&[0],&mut shared).is_err());
    }
    #[test]fn combined_analysis_charges_one_allowance(){
        let graph=Graph::build(&[Located{instruction:Instruction::Halt,span:Span{start:0,end:0}}]).unwrap();
        let mut work=1000;
        graph.dominance_and_frontiers_with_remaining(&mut work).unwrap();
        let spent=1000-work;
        let mut exact=spent;
        graph.dominance_and_frontiers_with_remaining(&mut exact).unwrap();
        assert_eq!(exact,0);
        let mut short=spent-1;
        assert!(graph.dominance_and_frontiers_with_remaining(&mut short).is_err());
        assert!(short<spent-1);
        let mut dominance=1000;
        graph.dominance_with_remaining(&mut dominance).unwrap();
        assert!(1000-dominance<spent);
    }
}
