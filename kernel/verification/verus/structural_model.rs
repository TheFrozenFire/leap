//! Syntactic equality of two subtrees in one immutable, acyclic AST arena.
use vstd::prelude::*;
use crate::{expr_ast::Node,node_model};
verus! {
    pub open spec fn valid(nodes:Seq<Node>) -> bool {
        forall |i:int| 0<=i<nodes.len() ==> node_model::children_before(#[trigger] nodes[i],i as nat)
    }
    pub open spec fn telescope(nodes:Seq<Node>,e:nat) -> Option<(nat,u32)>
        decreases e,
    {
        if e>=nodes.len() {None}
        else {match nodes[e as int] {
            Node::Sort(level)=>Some((0,level)),
            Node::Pi(_,body)=>if body<e {match telescope(nodes,body as nat) {
                Some((count,level))=>Some((count+1,level)),None=>None,
            }} else {None},
            _=>None,
        }}
    }
    pub open spec fn add_count(count:nat,result:Option<(nat,u32)>) -> Option<(nat,u32)> {
        match result {Some((n,l))=>Some((count+n,l)),None=>None}
    }
    pub open spec fn app_spine(nodes:Seq<Node>,e:u32) -> (u32,Seq<u32>)
        decreases e,
    {
        if e>=nodes.len() {(e,Seq::empty())}
        else {match nodes[e as int] {
            Node::App(f,a)=>if f<e {let (head,args)=app_spine(nodes,f);(head,args.push(a))} else {(e,Seq::empty())},
            _=>(e,Seq::empty()),
        }}
    }
    pub open spec fn same(nodes:Seq<Node>,a:nat,b:nat) -> bool
        decreases a,
    {
        if a>=nodes.len() || b>=nodes.len() {false}
        else if a==b {true}
        else if !node_model::children_before(nodes[a as int],a) {false}
        else {match (nodes[a as int],nodes[b as int]) {
            (Node::App(x,y),Node::App(u,v))|(Node::Lam(x,y),Node::Lam(u,v))|(Node::Pi(x,y),Node::Pi(u,v))=>same(nodes,x as nat,u as nat)&&same(nodes,y as nat,v as nat),
            (Node::Let(x,y,z),Node::Let(u,v,w))=>same(nodes,x as nat,u as nat)&&same(nodes,y as nat,v as nat)&&same(nodes,z as nat,w as nat),
            (Node::Proj(n,i,x),Node::Proj(m,j,y))=>n==m&&i==j&&same(nodes,x as nat,y as nat),
            _=>node_model::description(nodes[a as int])==node_model::description(nodes[b as int]),
        }}
    }
}
