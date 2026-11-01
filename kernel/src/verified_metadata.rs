//! Actual expression scope/free-variable metadata aggregation.
#![allow(clippy::question_mark)]
#[cfg(verus)]
use crate::dag;
#[cfg(verus)]
use crate::metadata_model::*;
use crate::{arena::Arena, expr_ast::Node, verified_scope};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub fn max_free(a:u32,b:u32) -> (result:u32)
    [ensures result as nat==maximum(a as nat,b as nat),]
    {if a>=b {a} else {b}}
}
verified_fn! {
    pub fn scopes(loose:&Arena<u64>,free:&Arena<u32>,node:&Node) -> (result:Option<(u64,u32)>)
    [requires loose.wf(),free.wf(),loose@.len()==free@.len(),
        dag::earlier(cell(*node,loose@.len()),loose@.len()),
        ensures match result {
            Some((bound,atoms))=>bound as nat==dag::cell_scope(loose@.map(|i:int,x:u64|x as nat),cell(*node,loose@.len()))
                && atoms as nat==node_free(free@.map(|i:int,x:u32|x as nat),*node),
            None=>matches!(*node,Node::Free(i) if i==u32::MAX),
        },]
    {
        let bound=match node {
            Node::Bound(i)=>verified_scope::variable_bound(*i),
            Node::App(a,b)=>verified_scope::scope_join(loose[*a as usize],loose[*b as usize]),
            Node::Pi(a,b)|Node::Lam(a,b)=>verified_scope::binder_bound(loose[*a as usize],loose[*b as usize]),
            Node::Let(a,v,b)=>verified_scope::let_bound(loose[*a as usize],loose[*v as usize],loose[*b as usize]),
            Node::Proj(_,_,a)=>loose[*a as usize],
            _=>0,
        };
        let atoms=match node {
            Node::Free(i)=>{match i.checked_add(1) {Some(value)=>value,None=>return None}},
            Node::App(a,b)|Node::Pi(a,b)|Node::Lam(a,b)=>max_free(free[*a as usize],free[*b as usize]),
            Node::Let(a,v,b)=>max_free(free[*a as usize],max_free(free[*v as usize],free[*b as usize])),
            Node::Proj(_,_,a)=>free[*a as usize],
            _=>0,
        };
        Some((bound,atoms))
    }
}
verified_fn! {
    pub fn shape(node:&Node,key:u32) -> (result:crate::scope_store::Shape)
    [ensures crate::scope_store::cell(result)==cell(*node,key as nat),]
    {
        use crate::scope_store::Shape;
        match node {
            Node::Bound(i)=>Shape::Bound(*i),
            Node::App(a,b)=>Shape::App(*a,*b),
            Node::Lam(a,b)=>Shape::Bind(true,*a,*b),
            Node::Pi(a,b)=>Shape::Bind(false,*a,*b),
            Node::Let(a,v,b)=>Shape::Let(*a,*v,*b),
            Node::Proj(n,i,a)=>Shape::Proj(*n,*i,*a),
            _=>Shape::Rigid(key),
        }
    }
}
verified_fn! {
    pub fn may_contain_free(nodes:&Arena<Node>,free:&Arena<u32>,e:u32,target:u32) -> (result:bool)
    [requires nodes.wf(),free.wf(),nodes@.len()==free@.len(),nodes@.len()<=u32::MAX as nat+1,
        e<nodes@.len(),dag::acyclic(cells(nodes@)),
        exact_free(nodes@,free@.map(|i:int,x:u32|x as nat)),
        ensures !result ==> !crate::abstraction::has_atom(dag::unfold(cells(nodes@),e as nat),target),]
    {
        match nodes.try_get(target as usize) {
            Some(Node::Free(var))=>{
                let found=free[e as usize] > *var;
                proof! {if !found {
                    assert(free@.map(|i:int,x:u32|x as nat)[e as int]==free@[e as int] as nat);
                    assert(read_free(nodes@,e as nat)==free@[e as int] as nat);
                    free_absent(nodes@,e,target,*var);
                }}
                found
            },
            _=>true,
        }
    }
}
