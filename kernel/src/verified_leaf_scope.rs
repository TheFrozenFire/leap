//! Universe handles and exact parameter occurrence for Sort and Const leaves.
use crate::{arena::Arena, expr_ast::Node, level_ast::Univ};
#[cfg(verus)]
use crate::{factory_model::*, level_scope_model::uses_only};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn levels_before(node: &Node, length: usize) -> (result: bool)
    [ensures result == (match *node {
        Node::Sort(index) => index < length,
        Node::Const(_, indices) => forall |i: int| 0 <= i < indices@.len()
            ==> #[trigger] indices@[i] < length,
        _ => true,
    }),]
    {
        match node {
            Node::Sort(index) => (*index as usize) < length,
            Node::Const(_, indices) => {
                let levels = indices.as_slice();
                let mut i = 0usize;
                verified_while! { (i < levels.len()) [invariant
                    i <= levels.len(), levels@ == indices@,
                    forall |j: int| 0 <= j < i ==> #[trigger] levels@[j] < length,
                    decreases levels.len() - i,
                ] {
                    if levels[i] as usize >= length {
                        return false;
                    }
                    i += 1;
                }}
                true
            }
            _ => true,
        }
    }
}
verified_fn! {
    pub(crate) fn parameters(node:&Node,source:&Arena<Univ>) -> (result:bool)
    [ensures result==!leaf_scoped(*node,source@),]
    {
        let params:&[u32]=&[];
        proof! {assert(params@ =~= Seq::<u32>::empty());}
        match node {
            Node::Sort(index)=>!crate::verified_level_scope::allowed(source,*index,params),
            Node::Const(_,indices)=>{
                let levels=indices.as_slice();
                let mut index=0usize;
                verified_while! {(index<levels.len()) [invariant index<=levels.len(),params@==Seq::<u32>::empty(),
                    levels@==indices@,
                    match *node {Node::Const(_,cs)=>cs@==levels@,_=>false},
                    forall |i:int| 0<=i<index ==> #[trigger] uses_only(source@,levels@[i] as nat,Seq::empty()),
                    decreases levels.len()-index,] {
                    if !crate::verified_level_scope::allowed(source,levels[index],params) {
                        proof! {
                            assert(!uses_only(source@,levels@[index as int] as nat,Seq::empty()));
                            assert(index<indices@.len());
                            assert(levels@[index as int]==indices@[index as int]);
                            assert(leaf_scoped(*node,source@) ==> uses_only(source@,indices@[index as int] as nat,Seq::empty()));
                            assert(!leaf_scoped(*node,source@));
                        }
                        return true;
                    }
                    proof! {assert(uses_only(source@,levels@[index as int] as nat,Seq::empty()));}
                    index+=1;
                }}
                false
            },
            _=>false,
        }
    }
}
