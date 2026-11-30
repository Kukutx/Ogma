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
// Metadata participates in admission even when it emits no instructions
// (for example unused extern declarations). This is a logical input cap,
// not a promise about memory already allocated by the caller.
const MAX_TEXT_BYTES:usize=16*1024*1024;
/// Shared admission allowance for a group of ASTs. Charge prospective
/// namespace expansion before a linker retains or rewrites a source unit.
#[derive(Clone,Copy,Debug)]
pub struct AstBudget{nodes:usize,text:usize}
impl Default for AstBudget{
    fn default()->Self{Self{nodes:MAX_NODES,text:MAX_TEXT_BYTES}}
}
impl AstBudget{
    /// Validate one unit and charge its logical nodes and text. A nonempty
    /// namespace reserves the bytes added to declarations and local calls
    /// by source-module qualification. Failure leaves the allowance intact.
    pub fn admit(&mut self,stmts:&[Stmt],namespace:&str)->Result<(),Diagnostic>{
        let mut next=*self;
        let prefix=if namespace.is_empty(){0}else{
            namespace.len().checked_add(1).ok_or_else(||error(Span{start:0,end:0},"AST identifier size limit exceeded"))?
        };
        validate_inner(stmts,&mut next,prefix)?;
        *self=next;Ok(())
    }
    fn qualified_name(&mut self,name:&str,prefix:usize,max:usize,s:Span)->Result<(),Diagnostic>{
        if name.len().checked_add(prefix).is_none_or(|n|n>max){
            return Err(error(s,"AST identifier size limit exceeded"));
        }
        self.name(name,true,s)?;
        self.text(prefix,s)
    }
    fn nodes(&mut self,n:usize,s:Span)->Result<(),Diagnostic>{
        self.nodes=self.nodes.checked_sub(n).ok_or_else(||error(s,"AST node limit exceeded"))?;
        Ok(())
    }
    fn text(&mut self,n:usize,s:Span)->Result<(),Diagnostic>{
        self.text=self.text.checked_sub(n).ok_or_else(||error(s,"AST text budget exceeded"))?;
        Ok(())
    }
    fn name(&mut self,name:&str,qualified:bool,s:Span)->Result<(),Diagnostic>{
        if name.len()>ogma_syntax::MAX_SOURCE_BYTES{return Err(error(s,"AST identifier size limit exceeded"));}
        self.text(name.len(),s)?;
        if (!qualified&&name.contains('.'))||!name.split('.').all(|part|{
            let mut bytes=part.bytes();
            bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')&&bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_')
        }){return Err(error(s,"invalid AST identifier"));}
        Ok(())
    }
    fn value(&mut self,v:&Value,s:Span)->Result<(),Diagnostic>{
        literal(v,s)?;
        if let Value::String(text)=v{self.text(text.len(),s)?;}
        Ok(())
    }
    fn params(&mut self,params:&[(String,ogma_syntax::parser::Type)],s:Span)->Result<(),Diagnostic>{
        if params.len()>128{return Err(error(s,"parameter limit exceeded"));}
        self.nodes(params.len(),s)?;
        let mut names=std::collections::BTreeSet::new();
        for (name,_) in params{
            self.name(name,false,s)?;
            if !names.insert(name){return Err(error(s,"duplicate parameter"));}
        }
        Ok(())
    }
}
enum Node<'a>{Statement(&'a Stmt,usize),Expression(&'a Expr,usize)}
fn push<'a>(pending:&mut Vec<Node<'a>>,budget:&mut AstBudget,node:Node<'a>)->Result<(),Diagnostic>{
    let (s,depth)=match &node{Node::Statement(s,d)=>(s.span,*d),Node::Expression(e,d)=>(e.span,*d)};
    if depth>MAX_DEPTH{return Err(error(s,"AST depth limit exceeded"));}
    budget.nodes(1,s)?;
    pending.push(node);Ok(())
}
pub(crate) fn validate(stmts:&[Stmt])->Result<(),Diagnostic>{
    AstBudget::default().admit(stmts,"")
}
#[cfg(test)]
fn validate_with_budget(stmts:&[Stmt],mut budget:AstBudget)->Result<(),Diagnostic>{
    validate_inner(stmts,&mut budget,0)
}
fn validate_inner(stmts:&[Stmt],budget:&mut AstBudget,prefix:usize)->Result<(),Diagnostic>{
    let mut pending=Vec::new();
    for s in stmts.iter().rev(){push(&mut pending,budget,Node::Statement(s,1))?;}
    while let Some(node)=pending.pop(){
        match node{
            Node::Statement(s,d)=>{
                span(s.span)?;
                // Schedule child nodes only after the parent metadata is
                // validated. Namespaces may qualify function/call names,
                // never local bindings or parameters.
                match &s.kind{
                    StmtKind::Block(items)=>{for child in items.iter().rev(){push(&mut pending,budget,Node::Statement(child,d+1))?;}}
                    StmtKind::Function(name,params,_,body)=>{
                        budget.qualified_name(name,prefix,ogma_bytecode::MAX_BODY_NAME_BYTES,s.span)?;budget.params(params,s.span)?;
                        push(&mut pending,budget,Node::Statement(body,d+1))?;
                    }
                    StmtKind::External(name,params,_)=>{
                        budget.qualified_name(name,prefix,ogma_bytecode::MAX_HOST_NAME_BYTES,s.span)?;budget.params(params,s.span)?;
                    }
                    StmtKind::If(cond,yes,no)=>{
                        if let Some(no)=no{push(&mut pending,budget,Node::Statement(no,d+1))?;}
                        push(&mut pending,budget,Node::Statement(yes,d+1))?;
                        push(&mut pending,budget,Node::Expression(cond,1))?;
                    }
                    StmtKind::While(cond,body)=>{
                        push(&mut pending,budget,Node::Statement(body,d+1))?;
                        push(&mut pending,budget,Node::Expression(cond,1))?;
                    }
                    StmtKind::For(name,low,high,body)=>{
                        budget.name(name,false,s.span)?;
                        push(&mut pending,budget,Node::Statement(body,d+1))?;
                        push(&mut pending,budget,Node::Expression(high,1))?;
                        push(&mut pending,budget,Node::Expression(low,1))?;
                    }
                    StmtKind::Loop(body)=>push(&mut pending,budget,Node::Statement(body,d+1))?,
                    StmtKind::Declare(_,_,name,init)=>{
                        budget.name(name,false,s.span)?;
                        if let Some(e)=init{push(&mut pending,budget,Node::Expression(e,1))?;}
                    }
                    StmtKind::Assign(name,e)=>{
                        budget.name(name,false,s.span)?;
                        push(&mut pending,budget,Node::Expression(e,1))?;
                    }
                    StmtKind::Print(e)|StmtKind::Expr(e)|StmtKind::Return(e)=>push(&mut pending,budget,Node::Expression(e,1))?,
                    StmtKind::Import(name)=>budget.name(name,false,s.span)?,
                    StmtKind::Break|StmtKind::Continue=>{}
                }
            }
            Node::Expression(e,d)=>{
                span(e.span)?;
                match &e.kind{
                    ExprKind::Literal(v)=>budget.value(v,e.span)?,
                    ExprKind::Name(name)=>budget.name(name,false,e.span)?,
                    ExprKind::Call(name,args)=>{
                        budget.qualified_name(name,if name.contains('.') {0}else{prefix},ogma_bytecode::MAX_BODY_NAME_BYTES,e.span)?;
                        if args.len()>128{return Err(error(e.span,"argument limit exceeded"));}
                        for a in args.iter().rev(){push(&mut pending,budget,Node::Expression(a,d+1))?;}
                    }
                    ExprKind::Array(args)=>{
                        if args.len()>ogma_syntax::parser::MAX_ARRAY_ELEMENTS{return Err(error(e.span,"array length limit exceeded"));}
                        for a in args.iter().rev(){push(&mut pending,budget,Node::Expression(a,d+1))?;}
                    }
                    ExprKind::Unary(_,a)|ExprKind::Length(a)=>push(&mut pending,budget,Node::Expression(a,d+1))?,
                    ExprKind::Binary(_,a,b)|ExprKind::Index(a,b)=>{
                        push(&mut pending,budget,Node::Expression(b,d+1))?;
                        push(&mut pending,budget,Node::Expression(a,d+1))?;
                    }
                    ExprKind::Conditional(c,a,b)=>{
                        for child in [b,a,c]{push(&mut pending,budget,Node::Expression(child,d+1))?;}
                    }
                    ExprKind::Match(subject,arms)=>{
                        if arms.len()>128{return Err(error(e.span,"match arm limit exceeded"));}
                        budget.nodes(arms.len(),e.span)?;
                        for (p,a) in arms.iter().rev(){
                            if let Pattern::Literal(v)=p{budget.value(v,a.span)?;}
                            push(&mut pending,budget,Node::Expression(a,d+1))?;
                        }
                        push(&mut pending,budget,Node::Expression(subject,d+1))?;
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
    #[test]fn module_admission_shares_allowance_and_precharges_qualification(){
        let s=Span{start:0,end:0};
        let call=|name:&str|Stmt{kind:StmtKind::Expr(Expr::new(ExprKind::Call(name.into(),vec![]),s).unwrap()),span:s};
        let mut budget=AstBudget{nodes:4,text:8};
        budget.admit(&[call("f")],"mod").unwrap();
        assert_eq!((budget.nodes,budget.text),(2,3));
        assert!(budget.admit(&[call("f")],"mod").unwrap_err().message.contains("AST text"));
        assert_eq!((budget.nodes,budget.text),(2,3));
        budget.admit(&[call("a.f")],"mod").unwrap();
        assert_eq!((budget.nodes,budget.text),(0,0));
    }
    #[test]fn declarations_admit_final_qualified_name_and_unique_parameters(){
        let span=Span{start:0,end:0};
        let make=|name:String|Stmt{span,kind:StmtKind::Function(name,vec![],ogma_syntax::parser::Type::Int,
            Box::new(Stmt{span,kind:StmtKind::Return(Expr::new(ExprKind::Literal(Value::Int(1)),span).unwrap())}))};
        let max=ogma_bytecode::MAX_BODY_NAME_BYTES;
        let mut budget=AstBudget::default();
        assert!(budget.admit(&[make("x".repeat(max-2))],"m").is_ok());
        let before=(budget.nodes,budget.text);
        assert!(budget.admit(&[make("x".repeat(max-1))],"m").unwrap_err().message.contains("identifier size"));
        assert_eq!((budget.nodes,budget.text),before);
        let external=Stmt{span,kind:StmtKind::External("x".repeat(ogma_bytecode::MAX_HOST_NAME_BYTES),vec![],ogma_syntax::parser::Type::Int)};
        assert!(budget.admit(core::slice::from_ref(&external),"").is_ok());
        assert!(budget.admit(&[external],"m").is_err());
        let mut duplicate=make("f".into());
        if let StmtKind::Function(_,params,_,_)=&mut duplicate.kind{
            params.extend([("a".into(),ogma_syntax::parser::Type::Int),("a".into(),ogma_syntax::parser::Type::Int)]);
        }
        let limits=ogma_bytecode::VerifyLimits{instructions:0,..ogma_bytecode::VerifyLimits::default()};
        assert!(crate::compile_with_limits(&[duplicate],limits).unwrap_err().message.contains("duplicate parameter"));
        assert!(crate::compile_with_limits(&[make("x".repeat(max+1))],limits).unwrap_err().message.contains("identifier size"));
    }
    #[test]fn metadata_counts_even_when_it_generates_no_bytecode(){
        use ogma_syntax::parser::Type;
        let s=Span{start:0,end:0};
        let stmts=[Stmt{kind:StmtKind::External("host.f".into(),vec![("a".into(),Type::Int),("b".into(),Type::Int)],Type::Int),span:s}];
        assert!(validate_with_budget(&stmts,AstBudget{nodes:3,text:8}).is_ok());
        assert!(validate_with_budget(&stmts,AstBudget{nodes:2,text:8}).unwrap_err().message.contains("AST node"));
        assert!(validate_with_budget(&stmts,AstBudget{nodes:3,text:7}).unwrap_err().message.contains("AST text"));
        let e=Expr::new(ExprKind::Literal(Value::String("abcd".into())),s).unwrap();
        let stmts=[Stmt{kind:StmtKind::Declare(false,None,"name".into(),Some(e)),span:s}];
        assert!(validate_with_budget(&stmts,AstBudget{nodes:2,text:8}).is_ok());
        assert!(validate_with_budget(&stmts,AstBudget{nodes:2,text:7}).unwrap_err().message.contains("AST text"));
        for name in ["","a.b","0name","bad/name","é"]{
            let stmt=Stmt{kind:StmtKind::Declare(false,Some(Type::Int),name.into(),None),span:s};
            assert!(crate::compile(&[stmt]).unwrap_err().message.contains("invalid AST identifier"));
        }
        let stmt=Stmt{kind:StmtKind::Declare(false,Some(Type::Int),"x".repeat(ogma_syntax::MAX_SOURCE_BYTES+1),None),span:s};
        assert!(crate::compile(&[stmt]).unwrap_err().message.contains("identifier size"));
    }
    #[test]fn externally_constructed_control_bodies_have_lexical_scopes(){
        use ogma_syntax::parser::Type;
        let s=Span{start:0,end:0};
        let declare=||Stmt{kind:StmtKind::Declare(false,Some(Type::Int),"local".into(),None),span:s};
        let condition=||Expr::new(ExprKind::Literal(Value::Bool(true)),s).unwrap();
        let branch=Stmt{kind:StmtKind::If(condition(),Box::new(declare()),Some(Box::new(declare()))),span:s};
        assert!(crate::compile(&[branch.clone(),declare()]).is_ok());
        let read=Stmt{kind:StmtKind::Print(Expr::new(ExprKind::Name("local".into()),s).unwrap()),span:s};
        assert!(crate::compile(&[branch,read]).unwrap_err().message.contains("undefined variable"));
        let low=Expr::new(ExprKind::Literal(Value::Int(0)),s).unwrap();
        let high=Expr::new(ExprKind::Literal(Value::Int(2)),s).unwrap();
        let range=Stmt{kind:StmtKind::For("local".into(),low,high,Box::new(declare())),span:s};
        assert!(crate::compile(&[range,declare()]).is_ok());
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
