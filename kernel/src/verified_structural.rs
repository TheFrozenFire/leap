//! Exact syntactic subtree comparison. No reduction or proof irrelevance.
#[cfg(verus)]
use crate::structural_model;
use crate::{expr_ast::Node, verified_arena::Arena};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn same(nodes:&Arena<Node>,a:u32,b:u32) -> (result:bool)
    [requires nodes.wf(),structural_model::valid(nodes@),a<nodes@.len(),b<nodes@.len(),
        ensures result==structural_model::same(nodes@,a as nat,b as nat),decreases a,]
    {
        if a==b {return true;}
        let left=&nodes[a as usize];let right=&nodes[b as usize];
        proof! {assert(crate::node_model::children_before(*left,a as nat));assert(crate::node_model::children_before(*right,b as nat));}
        match (left,right) {
            (Node::App(x,y),Node::App(u,v))|(Node::Lam(x,y),Node::Lam(u,v))|(Node::Pi(x,y),Node::Pi(u,v))=>same(nodes,*x,*u)&&same(nodes,*y,*v),
            (Node::Let(x,y,z),Node::Let(u,v,w))=>same(nodes,*x,*u)&&same(nodes,*y,*v)&&same(nodes,*z,*w),
            (Node::Proj(n,i,x),Node::Proj(m,j,y))=>n==m&&i==j&&same(nodes,*x,*y),
            _=>crate::verified_node_eq::same(left,right),
        }
    }
}

verified_fn! {
    pub(crate) fn sort_telescope(nodes:&Arena<Node>,e:u32) -> (result:Option<(usize,u32)>)
    [requires nodes.wf(),structural_model::valid(nodes@),e<nodes@.len(),
        ensures match result {
            Some((count,level))=>structural_model::telescope(nodes@,e as nat)==Some((count as nat,level)),
            None=>structural_model::telescope(nodes@,e as nat)==None,
        },]
    {
        let mut body=e;let mut count=0usize;
        verified_while! {((body as usize)<nodes.len()) [invariant nodes.wf(),structural_model::valid(nodes@),body<nodes@.len(),e<nodes@.len(),
            count as nat+body as nat<=e as nat,
            structural_model::telescope(nodes@,e as nat)==structural_model::add_count(count as nat,structural_model::telescope(nodes@,body as nat)),
            decreases body,] {
            match nodes[body as usize] {
                Node::Pi(_,tail)=>{
                    proof! {assert(crate::node_model::children_before(nodes@[body as int],body as nat));reveal_with_fuel(structural_model::telescope,2);}
                    count+=1;body=tail;
                },
                Node::Sort(level)=>return Some((count,level)),
                _=>return None,
            }
        }}
        None
    }
}

verified_fn! {
    pub(crate) fn head_arity(nodes:&Arena<Node>,e:u32) -> (result:(u32,usize))
    [requires nodes.wf(),structural_model::valid(nodes@),e<nodes@.len(),
        ensures result.0==structural_model::app_spine(nodes@,e).0,
            result.1==structural_model::app_spine(nodes@,e).1.len(),]
    {
        let mut head=e;let mut count=0usize;
        verified_while! {(matches!(nodes[head as usize],Node::App(..))) [
            invariant nodes.wf(),structural_model::valid(nodes@),head<nodes@.len(),e<nodes@.len(),
                count as nat+head as nat<=e as nat,
                structural_model::app_spine(nodes@,e).0==structural_model::app_spine(nodes@,head).0,
                structural_model::app_spine(nodes@,e).1.len()==count as nat+structural_model::app_spine(nodes@,head).1.len(),
            decreases head,] {
            match nodes[head as usize] {Node::App(f,_)=>{
                proof! {assert(crate::node_model::children_before(nodes@[head as int],head as nat));reveal_with_fuel(structural_model::app_spine,2);}
                head=f;count+=1;
            },_=>{unreachable!();}}
        }}
        proof! {reveal_with_fuel(structural_model::app_spine,2);}
        (head,count)
    }
}
verified_fn! {
    pub(crate) fn spine(nodes:&Arena<Node>,e:u32) -> (result:(u32,crate::small_args::Arguments))
    [requires nodes.wf(),structural_model::valid(nodes@),e<nodes@.len(),
        ensures result.0==structural_model::app_spine(nodes@,e).0,
            result.1@==structural_model::app_spine(nodes@,e).1,]
    {
        let mut head=e;let mut args=crate::small_args::Arguments::new();
        verified_while! {(matches!(nodes[head as usize],Node::App(..))) [
            invariant nodes.wf(),structural_model::valid(nodes@),head<nodes@.len(),e<nodes@.len(),
                args@.len()+head as nat<=e as nat,
                structural_model::app_spine(nodes@,e).0==structural_model::app_spine(nodes@,head).0,
                structural_model::app_spine(nodes@,e).1==structural_model::app_spine(nodes@,head).1+args@.reverse(),
            decreases head,] {
            match nodes[head as usize] {Node::App(f,a)=>{
                let _collected=snapshot!(args@);
                proof! {assert(crate::node_model::children_before(nodes@[head as int],head as nat));reveal_with_fuel(structural_model::app_spine,2);}
                args.push(a);
                proof! {
                    assert(args@.reverse() =~= seq![a]+_collected@.reverse());
                    assert(structural_model::app_spine(nodes@,f).1.push(a)+_collected@.reverse() =~= structural_model::app_spine(nodes@,f).1+args@.reverse());
                }
                head=f;
            },_=>{unreachable!();}}
        }}
        proof! {reveal_with_fuel(structural_model::app_spine,2);}
        args.reverse();
        (head,args)
    }
}
