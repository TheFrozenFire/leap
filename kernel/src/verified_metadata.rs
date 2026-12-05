//! Node shapes and free-variable metadata combination.
#![allow(clippy::question_mark)]
#[cfg(verus)]
use crate::dag;
#[cfg(verus)]
use crate::metadata_model::*;
use crate::expr_ast::Node;
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn max_free(a:u32,b:u32) -> (result:u32)
    [ensures result as nat==maximum(a as nat,b as nat),]
    {if a>=b {a} else {b}}
}
verified_fn! {
    pub(crate) fn shape(node:&Node,key:u32) -> (result:crate::scope_store::Shape)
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
