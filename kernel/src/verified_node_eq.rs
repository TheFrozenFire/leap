//! Immediate-node comparison independent of own AST Hash/PartialEq/Clone.
#![allow(clippy::op_ref)]
use crate::expr_ast::Node;
#[cfg(verus)]
use crate::{biguint_api, node_model::description};
use num_bigint::BigUint;
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    fn mix_hint(hash:u64,word:u64) -> (result:u64)
    []
    {hash.wrapping_mul(0xf1357aea2e62a9c5).wrapping_add(word)}
}
verified_fn! {
    pub fn fingerprint(node:&Node) -> (result:u64)
    []
    {
        match node {
            Node::Bound(i)=>mix_hint(1,*i as u64),
            Node::Free(i)=>mix_hint(2,*i as u64),
            Node::Sort(i)=>mix_hint(3,*i as u64),
            Node::Const(name,levels)=>{
                let levels=levels.as_slice();let mut hash=mix_hint(4,*name as u64);
                let mut i=0usize;
                verified_while! { (i<levels.len()) [invariant i<=levels.len(),decreases levels.len()-i,] {
                    hash=mix_hint(hash,levels[i] as u64);i+=1;
                }}
                hash
            },
            Node::App(a,b)=>mix_hint(mix_hint(5,*a as u64),*b as u64),
            Node::Lam(a,b)=>mix_hint(mix_hint(6,*a as u64),*b as u64),
            Node::Pi(a,b)=>mix_hint(mix_hint(7,*a as u64),*b as u64),
            Node::Let(a,v,b)=>mix_hint(mix_hint(mix_hint(8,*a as u64),*v as u64),*b as u64),
            Node::Proj(n,i,a)=>mix_hint(mix_hint(mix_hint(9,*n as u64),*i as u64),*a as u64),
            Node::Nat(n)=>{
                let digits=n.to_u32_digits();let mut hash=10u64;let mut i=0usize;
                verified_while! { (i<digits.len()) [invariant i<=digits.len(),decreases digits.len()-i,] {
                    hash=mix_hint(hash,digits[i] as u64);i+=1;
                }}
                hash
            },
            Node::Str(s)=>{
                let bytes=s.as_str().as_bytes();let mut hash=11u64;let mut i=0usize;
                verified_while! { (i<bytes.len()) [invariant i<=bytes.len(),decreases bytes.len()-i,] {
                    hash=mix_hint(hash,bytes[i] as u64);i+=1;
                }}
                hash
            },
        }
    }
}
verified_fn! {
    pub fn same_indices(a:&[u32],b:&[u32]) -> (result:bool)
    [ensures result==(a@==b@),]
    {
        if a.len()!=b.len() {return false;}
        let mut i=0usize;
        verified_while! {(i<a.len()) [invariant i<=a.len(),a.len()==b.len(),forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],decreases a.len()-i,] {
            if a[i]!=b[i] {return false;}i+=1;
        }}
        proof! {assert(a@ =~= b@);}
        true
    }
}
verified_fn! {
    pub fn same(a:&Node,b:&Node) -> (result:bool)
    [ensures result == (description(*a)==description(*b)),]
    {
        match (a,b) {
            (Node::Bound(a),Node::Bound(b))|(Node::Free(a),Node::Free(b))|(Node::Sort(a),Node::Sort(b))=>a==b,
            (Node::Const(a,x),Node::Const(b,y))=>{
                a==b && same_indices(x.as_slice(),y.as_slice())
            },
            (Node::App(a,b),Node::App(c,d))|(Node::Lam(a,b),Node::Lam(c,d))|(Node::Pi(a,b),Node::Pi(c,d))=>a==c && b==d,
            (Node::Let(a,v,b),Node::Let(c,w,d))=>a==c && v==w && b==d,
            (Node::Proj(n,i,a),Node::Proj(m,j,b))=>n==m && i==j && a==b,
            (Node::Nat(a),Node::Nat(b))=>{
                let equal=<BigUint as PartialEq>::eq(a,b);
                proof! {assert(equal == (biguint_api::number(**a)==biguint_api::number(**b)));}equal
            },
            (Node::Str(a),Node::Str(b))=>{
                let equal=a.as_str()==b.as_str();
                proof! {assert(equal == ((&**a)@==(&**b)@));}equal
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
    #[allow(dead_code)]
    pub fn clone_hint(node:&Node) -> (result:Node)
    [ensures description(result)==description(*node),]
    {
        match node {
            Node::Bound(i)=>Node::Bound(*i),Node::Free(i)=>Node::Free(*i),Node::Sort(i)=>Node::Sort(*i),
            Node::Const(n,levels)=>Node::Const(*n,levels.clone()),
            Node::App(a,b)=>Node::App(*a,*b),Node::Lam(a,b)=>Node::Lam(*a,*b),Node::Pi(a,b)=>Node::Pi(*a,*b),
            Node::Let(a,v,b)=>Node::Let(*a,*v,*b),Node::Proj(n,i,a)=>Node::Proj(*n,*i,*a),
            Node::Nat(n)=>Node::Nat(n.clone()),Node::Str(s)=>Node::Str(s.clone()),
        }
    }
}
