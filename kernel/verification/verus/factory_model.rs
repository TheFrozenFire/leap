//! Universe-scope facts about immediate expression descriptions.
use vstd::prelude::*;
use crate::{expr_ast::Node,level_ast::Univ,node_model::description,level_scope_model::uses_only};
verus! {
    pub open spec fn leaf_scoped(node:Node,levels:Seq<Univ>) -> bool {
        match node {
            Node::Sort(index)=>uses_only(levels,index as nat,Seq::empty()),
            Node::Const(_,indices)=>forall |i:int| 0<=i<(&*indices)@.len()
                ==> #[trigger] uses_only(levels,(&*indices)@[i] as nat,Seq::empty()),
            _=>true,
        }
    }
    pub proof fn description_scoped(a:Node,b:Node,levels:Seq<Univ>)
        requires description(a)==description(b),
        ensures leaf_scoped(a,levels)==leaf_scoped(b,levels),
    {
        match (a,b) {
            (Node::Const(_,x),Node::Const(_,y))=>{assert((&*x)@==(&*y)@);},
            _=>{},
        }
    }
    pub open spec fn extension(old:Seq<Node>,new:Seq<Node>,a:Seq<bool>,b:Seq<bool>,result:Option<u32>) -> bool {
        old.len()<=new.len() && a.len()==old.len() && b.len()==new.len()
        && new.take(old.len() as int)==old && b.take(a.len() as int)==a
        && match result {None=>new==old && b==a,Some(r)=>new.len()==old.len() || (new.len()==old.len()+1 && r as nat==old.len())}
    }
    pub open spec fn monomorphic_leaves(nodes:Seq<Node>,flags:Seq<bool>,levels:Seq<Univ>) -> bool {
        nodes.len()==flags.len() && forall |i:int| 0<=i<nodes.len() && !#[trigger] flags[i] ==> leaf_scoped(nodes[i],levels)
    }
    pub proof fn preserves_leaves(old:Seq<Node>,new:Seq<Node>,a:Seq<bool>,b:Seq<bool>,levels:Seq<Univ>,result:Option<u32>)
        requires extension(old,new,a,b,result),monomorphic_leaves(old,a,levels),
            match result {None=>true,Some(r)=>r<new.len() && (!b[r as int] ==> leaf_scoped(new[r as int],levels))},
        ensures monomorphic_leaves(new,b,levels),
    {
        assert forall |i:int| 0<=i<new.len() && !b[i] implies #[trigger] leaf_scoped(new[i],levels) by {
            if i<old.len() {assert(new[i]==old[i]);assert(b[i]==a[i]);}
            else {let r=result.unwrap();assert(i==r as int);}
        }
    }

    pub proof fn extension_same(nodes:Seq<Node>,flags:Seq<bool>)
        requires nodes.len()==flags.len(),
        ensures forall |result:Option<u32>| #[trigger] extension(nodes,nodes,flags,flags,result),
    {
        assert(nodes.take(nodes.len() as int) =~= nodes);assert(flags.take(flags.len() as int) =~= flags);
    }
    pub proof fn extension_push(nodes:Seq<Node>,flags:Seq<bool>,node:Node,flag:bool)
        requires nodes.len()==flags.len(),nodes.len()<=u32::MAX,
        ensures extension(nodes,nodes.push(node),flags,flags.push(flag),Some(nodes.len() as u32)),
    {
        assert(nodes.push(node).take(nodes.len() as int) =~= nodes);assert(flags.push(flag).take(flags.len() as int) =~= flags);
    }

    pub proof fn leaf_scope_extension(node:Node,old:Seq<Univ>,new:Seq<Univ>)
        requires crate::level_scope_model::prefix(old,new),leaf_scoped(node,old),
        ensures leaf_scoped(node,new),
    {
        match node {
            Node::Sort(index)=>{crate::level_scope_model::allowed_prefix(old,new,index as nat,Seq::empty());},
            Node::Const(_,indices)=>{
                assert forall |i:int| 0<=i<(&*indices)@.len() implies
                    #[trigger] uses_only(new,(&*indices)@[i] as nat,Seq::empty()) by {
                    assert(uses_only(old,(&*indices)@[i] as nat,Seq::empty()));
                    crate::level_scope_model::allowed_prefix(old,new,(&*indices)@[i] as nat,Seq::empty());
                }
            },_=>{},
        }
    }
    pub proof fn scoped_level_extension(nodes:Seq<Node>,flags:Seq<bool>,old:Seq<Univ>,new:Seq<Univ>)
        requires monomorphic_leaves(nodes,flags,old),crate::level_scope_model::prefix(old,new),
        ensures monomorphic_leaves(nodes,flags,new),
    {
        assert forall |i:int| 0<=i<nodes.len() && !flags[i] implies #[trigger] leaf_scoped(nodes[i],new) by {
            assert(leaf_scoped(nodes[i],old));leaf_scope_extension(nodes[i],old,new);
        }
    }

}
