//! Immediate-node comparison independent of own AST Hash/PartialEq/Clone.
#![allow(clippy::op_ref)]
use crate::expr_ast::Node;
#[cfg(verus)]
use crate::{biguint_api, node_model::description};
use num_bigint::BigUint;
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub fn same(a:&Node,b:&Node) -> (result:bool)
    [ensures result ==> description(*a)==description(*b),]
    {
        match (a,b) {
            (Node::Bound(a),Node::Bound(b))|(Node::Free(a),Node::Free(b))|(Node::Sort(a),Node::Sort(b))=>a==b,
            (Node::Const(a,x),Node::Const(b,y))=>{
                let equal=a==b && (&**x)==(&**y);
                proof! {assert(equal ==> (&**x)@==(&**y)@);}
                equal
            },
            (Node::App(a,b),Node::App(c,d))|(Node::Lam(a,b),Node::Lam(c,d))|(Node::Pi(a,b),Node::Pi(c,d))=>a==c && b==d,
            (Node::Let(a,v,b),Node::Let(c,w,d))=>a==c && v==w && b==d,
            (Node::Proj(n,i,a),Node::Proj(m,j,b))=>n==m && i==j && a==b,
            (Node::Nat(a),Node::Nat(b))=>{
                let equal=<BigUint as PartialEq>::eq(a,b);
                proof! {assert(equal ==> biguint_api::number(*a)==biguint_api::number(*b));}equal
            },
            (Node::Str(a),Node::Str(b))=>{
                let equal=(&**a)==(&**b);
                proof! {assert(equal ==> (&**a)@==(&**b)@);}equal
            },
            _=>false,
        }
    }
}

verified_fn! {
    pub fn children_before(node:&Node,length:usize) -> (result:bool)
    [ensures result==crate::node_model::children_before(*node,length as nat),]
    {match node {
        Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>(*a as usize)<length && (*b as usize)<length,
        Node::Let(a,v,b)=>(*a as usize)<length && (*v as usize)<length && (*b as usize)<length,
        Node::Proj(_,_,a)=>(*a as usize)<length,_=>true,
    }}
}
verified_fn! {
    pub fn clone_hint(node:&Node) -> (result:Node)
    [ensures description(result)==description(*node),]
    {
        match node {
            Node::Bound(i)=>Node::Bound(*i),Node::Free(i)=>Node::Free(*i),Node::Sort(i)=>Node::Sort(*i),
            Node::Const(n,levels)=>Node::Const(*n,levels.clone()),
            Node::App(a,b)=>Node::App(*a,*b),Node::Lam(a,b)=>Node::Lam(*a,*b),Node::Pi(a,b)=>Node::Pi(*a,*b),
            Node::Let(a,v,b)=>Node::Let(*a,*v,*b),Node::Proj(n,i,a)=>Node::Proj(*n,*i,*a),
            Node::Nat(n)=>Node::Nat(<BigUint as Clone>::clone(n)),Node::Str(s)=>Node::Str(s.clone()),
        }
    }
}
