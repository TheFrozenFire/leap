//! Immediate expression descriptions, with extensional leaf payloads.
use vstd::prelude::*;
use crate::{expr_ast::Node,biguint_api};
verus! {
    pub enum Description {
        Bound(u32),Free(u32),Sort(u32),Const(u32,Seq<u32>),App(u32,u32),Lam(u32,u32),Pi(u32,u32),
        Let(u32,u32,u32),Proj(u32,u32,u32),Nat(nat),Str(Seq<char>),
    }
    pub open spec fn description(node:Node) -> Description {
        match node {
            Node::Bound(i)=>Description::Bound(i),Node::Free(i)=>Description::Free(i),Node::Sort(i)=>Description::Sort(i),
            Node::Const(n,levels)=>Description::Const(n,(&*levels)@),
            Node::App(a,b)=>Description::App(a,b),Node::Lam(a,b)=>Description::Lam(a,b),Node::Pi(a,b)=>Description::Pi(a,b),
            Node::Let(a,v,b)=>Description::Let(a,v,b),Node::Proj(n,i,a)=>Description::Proj(n,i,a),
            Node::Nat(n)=>Description::Nat(biguint_api::number(n)),Node::Str(s)=>Description::Str((&*s)@),
        }
    }
    pub open spec fn children_before(node:Node,length:nat) -> bool {
        match node {
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>a<length && b<length,
            Node::Let(a,v,b)=>a<length && v<length && b<length,
            Node::Proj(_,_,a)=>a<length,_=>true,
        }
    }

}
