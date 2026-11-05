//! Model of the actual expression enum; bounds are mathematical naturals.
use vstd::prelude::*;
use crate::{expr_ast::Node,dag};
verus! {
    pub open spec fn maximum(a:nat,b:nat) -> nat {if a>=b {a} else {b}}
    pub open spec fn cell(node:Node,i:nat) -> dag::Cell {
        match node {
            Node::Bound(index)=>dag::Cell::Var(index as nat),
            Node::App(a,b)=>dag::Cell::App(a as nat,b as nat),
            Node::Lam(a,b)=>dag::Cell::Bind(true,a as nat,b as nat),
            Node::Pi(a,b)=>dag::Cell::Bind(false,a as nat,b as nat),
            Node::Let(a,v,b)=>dag::Cell::Let(a as nat,v as nat,b as nat),
            Node::Proj(n,k,a)=>dag::Cell::Proj(n,k,a as nat),
            _=>dag::Cell::Atom(i as u32),
        }
    }
    pub open spec fn cells(nodes:Seq<Node>) -> Seq<dag::Cell> {
        nodes.map(|i:int,node:Node|cell(node,i as nat))
    }
    pub open spec fn node_free(counts:Seq<nat>,node:Node) -> nat {
        match node {
            Node::Free(i)=>i as nat+1,
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>maximum(counts[a as int],counts[b as int]),
            Node::Let(a,v,b)=>maximum(counts[a as int],maximum(counts[v as int],counts[b as int])),
            Node::Proj(_,_,a)=>counts[a as int],
            _=>0,
        }
    }
    pub open spec fn read_free(nodes:Seq<Node>,index:nat) -> nat
        decreases index,
    {
        if index>=nodes.len() || !dag::earlier(cell(nodes[index as int],index),index) {0}
        else {match nodes[index as int] {
            Node::Free(i)=>i as nat+1,
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>maximum(read_free(nodes,a as nat),read_free(nodes,b as nat)),
            Node::Let(a,v,b)=>maximum(read_free(nodes,a as nat),maximum(read_free(nodes,v as nat),read_free(nodes,b as nat))),
            Node::Proj(_,_,a)=>read_free(nodes,a as nat),
            _=>0,
        }}
    }
    pub open spec fn exact_free(nodes:Seq<Node>,counts:Seq<nat>) -> bool {
        nodes.len()==counts.len() && forall |i:int| 0<=i<nodes.len() ==> #[trigger] counts[i]==read_free(nodes,i as nat)
    }
    pub proof fn cells_push(nodes:Seq<Node>,node:Node)
        ensures cells(nodes.push(node))==cells(nodes).push(cell(node,nodes.len())),
    {
        assert(cells(nodes.push(node)) =~= cells(nodes).push(cell(node,nodes.len())));
    }
    pub proof fn free_prefix(old:Seq<Node>,new:Seq<Node>,length:nat,index:nat)
        requires length<=old.len(),length<=new.len(),index<length,
            forall |i:int| 0<=i<length ==> old[i]==new[i],
        ensures read_free(old,index)==read_free(new,index),
        decreases index,
    {
        reveal_with_fuel(read_free,2);
        assert(old[index as int]==new[index as int]);
        if dag::earlier(cell(old[index as int],index),index) {
            match old[index as int] {
                Node::App(a,b)|Node::Pi(a,b)|Node::Lam(a,b)=>{
                    free_prefix(old,new,length,a as nat);free_prefix(old,new,length,b as nat);
                },
                Node::Let(a,v,b)=>{
                    free_prefix(old,new,length,a as nat);free_prefix(old,new,length,v as nat);free_prefix(old,new,length,b as nat);
                },
                Node::Proj(_,_,a)=>{free_prefix(old,new,length,a as nat);},
                _=>{},
            }
        }
    }
    pub proof fn append_free(nodes:Seq<Node>,counts:Seq<nat>,node:Node)
        requires exact_free(nodes,counts),dag::earlier(cell(node,nodes.len()),nodes.len()),
        ensures exact_free(nodes.push(node),counts.push(node_free(counts,node))),
    {
        assert forall |i:int| 0<=i<nodes.push(node).len() implies
            #[trigger] counts.push(node_free(counts,node))[i]==read_free(nodes.push(node),i as nat) by {
            if i<nodes.len() {
                free_prefix(nodes,nodes.push(node),nodes.len(),i as nat);
                assert(counts[i]==read_free(nodes,i as nat));
            } else {
                assert(i==nodes.len());
                reveal_with_fuel(read_free,2);
                match node {
                    Node::App(a,b)|Node::Pi(a,b)|Node::Lam(a,b)=>{
                        free_prefix(nodes,nodes.push(node),nodes.len(),a as nat);
                        free_prefix(nodes,nodes.push(node),nodes.len(),b as nat);
                        assert(counts[a as int]==read_free(nodes,a as nat));
                        assert(counts[b as int]==read_free(nodes,b as nat));
                    },
                    Node::Let(a,v,b)=>{
                        free_prefix(nodes,nodes.push(node),nodes.len(),a as nat);
                        free_prefix(nodes,nodes.push(node),nodes.len(),v as nat);
                        free_prefix(nodes,nodes.push(node),nodes.len(),b as nat);
                        assert(counts[a as int]==read_free(nodes,a as nat));
                        assert(counts[v as int]==read_free(nodes,v as nat));
                        assert(counts[b as int]==read_free(nodes,b as nat));
                    },
                    Node::Proj(_,_,a)=>{
                        free_prefix(nodes,nodes.push(node),nodes.len(),a as nat);
                        assert(counts[a as int]==read_free(nodes,a as nat));
                    },
                    _=>{},
                }
            }
        }
    }
    pub proof fn rewind_free(nodes:Seq<Node>,counts:Seq<nat>,length:nat)
        requires exact_free(nodes,counts),length<=nodes.len(),
        ensures exact_free(nodes.take(length as int),counts.take(length as int)),
    {
        assert forall |i:int| 0<=i<length implies #[trigger] counts.take(length as int)[i]
            ==read_free(nodes.take(length as int),i as nat) by {
            free_prefix(nodes,nodes.take(length as int),length,i as nat);
        }
    }
    pub proof fn free_absent(nodes:Seq<Node>,e:u32,target:u32,var:u32)
        requires nodes.len()<=u32::MAX as nat+1,dag::acyclic(cells(nodes)),e<nodes.len(),
            target<nodes.len(),nodes[target as int]==Node::Free(var),read_free(nodes,e as nat)<=var,
        ensures !crate::abstraction::has_atom(dag::unfold(cells(nodes),e as nat),target),
        decreases e,
    {
        dag::acyclic_at(cells(nodes),e as int);
        assert(cells(nodes)[e as int]==cell(nodes[e as int],e as nat));
        reveal_with_fuel(read_free,2);reveal_with_fuel(dag::unfold,2);
        reveal_with_fuel(crate::abstraction::has_atom,2);
        match nodes[e as int] {
            Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>{
                free_absent(nodes,a,target,var);free_absent(nodes,b,target,var);
            },
            Node::Let(a,v,b)=>{
                free_absent(nodes,a,target,var);free_absent(nodes,v,target,var);free_absent(nodes,b,target,var);
            },
            Node::Proj(_,_,a)=>{free_absent(nodes,a,target,var);},
            Node::Bound(_)=>{},
            Node::Free(_)=>{assert(e!=target);},
            _=>{assert(e!=target);},
        }
    }

}
