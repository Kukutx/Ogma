//! Validate the actual public AST, not the cached expression height.
//! Parser-generated trees satisfy these limits; direct mutation need not.
use ogma_syntax::parser::{Expr,ExprKind,Stmt,StmtKind,Pattern,Value};
use ogma_diagnostics::{Diagnostic,Span};
const MAX_NODES:usize=1_000_000;
const MAX_DEPTH:usize=128;
fn error(span:Span,message:&str)->Diagnostic{Diagnostic::new(span,message)}
fn span(s:Span)->Result<(),Diagnostic>{
    if s.start>s.end||s.end>u32::MAX as usize{return Err(error(s,"invalid AST source span"));}
    Ok(())
}
fn literal(v:&Value,s:Span)->Result<(),Diagnostic>{
    match v{
        Value::Array(_)=>Err(error(s,"array literals require an array expression")),
        Value::Float(x) if !x.is_finite()=>Err(error(s,"non-finite literal")),
        Value::String(x) if x.len()>ogma_syntax::parser::MAX_STRING_BYTES=>Err(error(s,"string size limit exceeded")),
        _=>Ok(())
    }
}
enum Node<'a>{Statement(&'a Stmt,usize),Expression(&'a Expr,usize)}
pub(crate) fn validate<'a>(stmts:&'a [Stmt])->Result<(),Diagnostic>{
    let mut work=MAX_NODES;
    // Each scheduled node is charged before insertion, so a wide externally
    // constructed tree cannot allocate an unbounded traversal worklist.
    let mut pending=Vec::new();
    fn push<'a>(pending:&mut Vec<Node<'a>>,work:&mut usize,node:Node<'a>)->Result<(),Diagnostic>{
        let (s,depth)=match &node{Node::Statement(s,d)=>(s.span,*d),Node::Expression(e,d)=>(e.span,*d)};
        if depth>MAX_DEPTH{return Err(error(s,"AST depth limit exceeded"));}
        *work=work.checked_sub(1).ok_or_else(||error(s,"AST node limit exceeded"))?;
        pending.push(node);Ok(())
    }
    for s in stmts.iter().rev(){push(&mut pending,&mut work,Node::Statement(s,1))?;}
    while let Some(node)=pending.pop(){
        match node{
            Node::Statement(s,d)=>{
                span(s.span)?;
                let mut stmt=|s:&'a Stmt|push(&mut pending,&mut work,Node::Statement(s,d+1));
                // Use explicit pushes for mixed statement/expression edges.
                match &s.kind{
                    StmtKind::Block(items)=>{for child in items.iter().rev(){stmt(child)?;}}
                    StmtKind::Function(_,params,_,body)=>{
                        if params.len()>128{return Err(error(s.span,"parameter limit exceeded"));}
                        // Function declarations introduce their own body.
                        stmt(body)?;
                    }
                    StmtKind::External(_,params,_)=>{
                        if params.len()>128{return Err(error(s.span,"parameter limit exceeded"));}
                    }
                    StmtKind::If(cond,yes,no)=>{
                        if let Some(no)=no{stmt(no)?;}
                        stmt(yes)?;
                        push(&mut pending,&mut work,Node::Expression(cond,1))?;
                    }
                    StmtKind::While(cond,body)=>{
                        stmt(body)?;push(&mut pending,&mut work,Node::Expression(cond,1))?;
                    }
                    StmtKind::For(_,low,high,body)=>{
                        stmt(body)?;
                        push(&mut pending,&mut work,Node::Expression(high,1))?;
                        push(&mut pending,&mut work,Node::Expression(low,1))?;
                    }
                    StmtKind::Loop(body)=>stmt(body)?,
                    StmtKind::Declare(_,_,_,Some(e))|StmtKind::Assign(_,e)|StmtKind::Print(e)|StmtKind::Expr(e)|StmtKind::Return(e)=>{
                        push(&mut pending,&mut work,Node::Expression(e,1))?;
                    }
                    StmtKind::Declare(_,_,_,None)|StmtKind::Import(_)|StmtKind::Break|StmtKind::Continue=>{}
                }
            }
            Node::Expression(e,d)=>{
                span(e.span)?;
                let mut child=|e:&'a Expr|push(&mut pending,&mut work,Node::Expression(e,d+1));
                match &e.kind{
                    ExprKind::Literal(v)=>literal(v,e.span)?,
                    ExprKind::Name(_)=>{},
                    ExprKind::Call(_,args)=>{
                        if args.len()>128{return Err(error(e.span,"argument limit exceeded"));}
                        for a in args.iter().rev(){child(a)?;}
                    }
                    ExprKind::Array(args)=>{
                        if args.len()>ogma_syntax::parser::MAX_ARRAY_ELEMENTS{return Err(error(e.span,"array length limit exceeded"));}
                        for a in args.iter().rev(){child(a)?;}
                    }
                    ExprKind::Unary(_,a)|ExprKind::Length(a)=>child(a)?,
                    ExprKind::Binary(_,a,b)|ExprKind::Index(a,b)=>{child(b)?;child(a)?;}
                    ExprKind::Conditional(c,a,b)=>{child(b)?;child(a)?;child(c)?;}
                    ExprKind::Match(subject,arms)=>{
                        if arms.len()>128{return Err(error(e.span,"match arm limit exceeded"));}
                        for (p,a) in arms.iter().rev(){
                            if let Pattern::Literal(v)=p{literal(v,a.span)?;}
                            child(a)?;
                        }
                        child(subject)?;
                    }
                }
            }
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests{
    use super::*;
    use ogma_syntax::parser::Op;
    #[test]fn mutated_cached_height_does_not_bypass_depth_limit(){
        let s=Span{start:0,end:0};
        let leaf=||Expr::new(ExprKind::Literal(Value::Int(1)),s).unwrap();
        let mut e=leaf();
        for _ in 0..129{
            let mut parent=leaf();
            parent.kind=ExprKind::Unary(Op::Neg,Box::new(e));e=parent;
        }
        let stmt=Stmt{kind:StmtKind::Print(e),span:s};
        assert!(crate::compile(&[stmt]).unwrap_err().message.contains("AST depth"));
        let mut stmt=Stmt{kind:StmtKind::Break,span:s};
        for _ in 0..129{stmt=Stmt{kind:StmtKind::Loop(Box::new(stmt)),span:s};}
        assert!(crate::compile(&[stmt]).unwrap_err().message.contains("AST depth"));
    }
    #[test]fn external_ast_checks_limits_before_codegen(){
        let s=Span{start:0,end:0};
        let e=Expr::new(ExprKind::Literal(Value::Float(f64::NAN)),s).unwrap();
        assert!(crate::compile(&[Stmt{kind:StmtKind::Print(e),span:s}]).unwrap_err().message.contains("non-finite"));
        let e=Expr::new(ExprKind::Literal(Value::Int(1)),s).unwrap();
        let array=Expr::new(ExprKind::Array(vec![e;1025]),s).unwrap();
        assert!(crate::compile(&[Stmt{kind:StmtKind::Print(array),span:s}]).unwrap_err().message.contains("array length"));
    }
}
