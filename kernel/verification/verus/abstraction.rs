//! Closing a free atom under a new binder. Runtime refinement is separate.
use vstd::prelude::*;
#[cfg(not(abstraction_shared_syntax))]
#[path="dag.rs"]
mod dag;
use crate::dag::syntax::{self,Tree,Env,Algebra,reading,loose,push};
verus! {
    pub open spec fn has_atom(t:Tree,target:u32) -> bool
        decreases t,
    {
        match t {
            Tree::Var(_)=>false,Tree::Atom(key)=>key==target,
            Tree::App(a,b)|Tree::Bind(_,a,b)=>has_atom(*a,target)||has_atom(*b,target),
            Tree::Let(a,v,b)=>has_atom(*a,target)||has_atom(*v,target)||has_atom(*b,target),
            Tree::Proj(_,_,a)=>has_atom(*a,target),
        }
    }
    pub open spec fn abstract_atom(t:Tree,target:u32,depth:nat) -> Tree
        decreases t,
    {
        match t {
            Tree::Var(_)=>t,
            Tree::Atom(key)=>if key==target {Tree::Var(depth)} else {t},
            Tree::App(a,b)=>Tree::App(Box::new(abstract_atom(*a,target,depth)),Box::new(abstract_atom(*b,target,depth))),
            Tree::Bind(k,a,b)=>Tree::Bind(k,Box::new(abstract_atom(*a,target,depth)),Box::new(abstract_atom(*b,target,depth+1))),
            Tree::Let(a,v,b)=>Tree::Let(Box::new(abstract_atom(*a,target,depth)),Box::new(abstract_atom(*v,target,depth)),Box::new(abstract_atom(*b,target,depth+1))),
            Tree::Proj(n,i,a)=>Tree::Proj(n,i,Box::new(abstract_atom(*a,target,depth))),
        }
    }
    pub proof fn absent_unchanged(t:Tree,target:u32,depth:nat)
        requires !has_atom(t,target),
        ensures abstract_atom(t,target,depth)==t,
        decreases t,
    {
        reveal_with_fuel(abstract_atom,2);
        match t {
            Tree::Var(_)|Tree::Atom(_)=>{},
            Tree::App(a,b)=>{absent_unchanged(*a,target,depth);absent_unchanged(*b,target,depth);},
            Tree::Bind(_,a,b)=>{absent_unchanged(*a,target,depth);absent_unchanged(*b,target,depth+1);},
            Tree::Let(a,v,b)=>{absent_unchanged(*a,target,depth);absent_unchanged(*v,target,depth);absent_unchanged(*b,target,depth+1);},
            Tree::Proj(_,_,a)=>{absent_unchanged(*a,target,depth);},
        }
    }
    pub proof fn removes_target(t:Tree,target:u32,depth:nat)
        ensures !has_atom(abstract_atom(t,target,depth),target),
        decreases t,
    {
        reveal_with_fuel(abstract_atom,2);reveal_with_fuel(has_atom,2);
        match t {
            Tree::Var(_)|Tree::Atom(_)=>{},
            Tree::App(a,b)=>{removes_target(*a,target,depth);removes_target(*b,target,depth);},
            Tree::Bind(_,a,b)=>{removes_target(*a,target,depth);removes_target(*b,target,depth+1);},
            Tree::Let(a,v,b)=>{removes_target(*a,target,depth);removes_target(*v,target,depth);removes_target(*b,target,depth+1);},
            Tree::Proj(_,_,a)=>{removes_target(*a,target,depth);},
        }
    }
    pub open spec fn prefix_agrees<V>(old:Env<V>,new:Env<V>,depth:nat) -> bool {
        forall |i:nat| i<depth ==> #[trigger] old(i)==new(i)
    }
    pub proof fn push_agrees<V>(old:Env<V>,new:Env<V>,depth:nat,x:V)
        requires prefix_agrees(old,new,depth),
        ensures prefix_agrees(push(old,x),push(new,x),depth+1),
    {
        assert forall |i:nat| i<depth+1 implies #[trigger] push(old,x)(i)==push(new,x)(i) by {
            if i>0 {assert(old((i-1) as nat)==new((i-1) as nat));}
        }
    }
    pub proof fn abstraction_reading<V>(t:Tree,target:u32,depth:nat,old:Env<V>,new:Env<V>,algebra:Algebra<V>)
        requires loose(t)<=depth,prefix_agrees(old,new,depth),(algebra.0)(target)==new(depth),
        ensures reading(abstract_atom(t,target,depth),new,algebra)==reading(t,old,algebra),
        decreases t,
    {
        syntax::all_algebras_extensional(algebra);
        reveal_with_fuel(reading,3);reveal_with_fuel(abstract_atom,2);reveal_with_fuel(loose,2);
        match t {
            Tree::Var(i)=>{assert(i<depth);},
            Tree::Atom(_)=>{},
            Tree::App(a,b)=>{
                abstraction_reading(*a,target,depth,old,new,algebra);
                abstraction_reading(*b,target,depth,old,new,algebra);
            },
            Tree::Bind(k,a,b)=>{
                abstraction_reading(*a,target,depth,old,new,algebra);
                assert forall |x:V| reading(abstract_atom(*b,target,depth+1),push(new,x),algebra)
                    ==reading(*b,push(old,x),algebra) by {
                    push_agrees(old,new,depth,x);
                    abstraction_reading(*b,target,depth+1,push(old,x),push(new,x),algebra);
                }
                assert((|x:V|reading(abstract_atom(*b,target,depth+1),push(new,x),algebra)) =~=
                    (|x:V|reading(*b,push(old,x),algebra)));
            },
            Tree::Let(_,v,b)=>{
                abstraction_reading(*v,target,depth,old,new,algebra);
                let x=reading(*v,old,algebra);
                push_agrees(old,new,depth,x);
                abstraction_reading(*b,target,depth+1,push(old,x),push(new,x),algebra);
            },
            Tree::Proj(_,_,a)=>{abstraction_reading(*a,target,depth,old,new,algebra);},
        }
    }
    pub proof fn closes_outer_atom<V>(t:Tree,target:u32,env:Env<V>,algebra:Algebra<V>)
        requires loose(t)==0,
        ensures reading(abstract_atom(t,target,0),push(env,(algebra.0)(target)),algebra)==reading(t,env,algebra),
    {abstraction_reading(t,target,0,env,push(env,(algebra.0)(target)),algebra);}

    pub open spec fn agrees_except<V>(a:Algebra<V>,b:Algebra<V>,target:u32) -> bool {
        a.1==b.1 && a.2==b.2 && a.3==b.3
            && forall |key:u32| key!=target ==> #[trigger] (a.0)(key)==(b.0)(key)
    }
    pub proof fn reading_without_target<V>(t:Tree,target:u32,env:Env<V>,a:Algebra<V>,b:Algebra<V>)
        requires !has_atom(t,target),agrees_except(a,b,target),
        ensures reading(t,env,a)==reading(t,env,b),
        decreases t,
    {
        syntax::all_algebras_extensional(a);syntax::all_algebras_extensional(b);
        reveal_with_fuel(reading,3);
        match t {
            Tree::Var(_)=>{},Tree::Atom(key)=>{assert(key!=target);},
            Tree::App(x,y)=>{reading_without_target(*x,target,env,a,b);reading_without_target(*y,target,env,a,b);},
            Tree::Bind(_,x,y)=>{
                reading_without_target(*x,target,env,a,b);
                assert forall |value:V| reading(*y,push(env,value),a)==reading(*y,push(env,value),b) by {
                    reading_without_target(*y,target,push(env,value),a,b);
                }
                assert((|value:V|reading(*y,push(env,value),a)) =~= (|value:V|reading(*y,push(env,value),b)));
            },
            Tree::Let(_,v,body)=>{
                reading_without_target(*v,target,env,a,b);
                reading_without_target(*body,target,push(env,reading(*v,env,a)),a,b);
            },
            Tree::Proj(_,_,x)=>{reading_without_target(*x,target,env,a,b);},
        }
    }
    pub open spec fn assign_atom<V>(algebra:Algebra<V>,target:u32,value:V) -> Algebra<V> {
        (|key:u32|if key==target {value} else {(algebra.0)(key)},algebra.1,algebra.2,algebra.3)
    }
    pub proof fn full_closing_reading<V>(t:Tree,target:u32,env:Env<V>,algebra:Algebra<V>,value:V)
        requires loose(t)==0,
        ensures reading(abstract_atom(t,target,0),push(env,value),algebra)
            ==reading(t,env,assign_atom(algebra,target,value)),
    {
        let assigned=assign_atom(algebra,target,value);
        closes_outer_atom(t,target,env,assigned);
        removes_target(t,target,0);
        reading_without_target(abstract_atom(t,target,0),target,push(env,value),assigned,algebra);
    }
    pub proof fn binder_closing_reading<V>(domain:Tree,body:Tree,target:u32,env:Env<V>,algebra:Algebra<V>,kind:bool)
        requires loose(body)==0,
        ensures reading(Tree::Bind(kind,Box::new(domain),Box::new(abstract_atom(body,target,0))),env,algebra)
            ==(algebra.2)(kind,reading(domain,env,algebra),|value:V|reading(body,env,assign_atom(algebra,target,value))),
    {
        syntax::all_algebras_extensional(algebra);
        assert forall |value:V| reading(abstract_atom(body,target,0),push(env,value),algebra)
            ==reading(body,env,assign_atom(algebra,target,value)) by {
            full_closing_reading(body,target,env,algebra,value);
        }
        assert((|value:V|reading(abstract_atom(body,target,0),push(env,value),algebra)) =~=
            (|value:V|reading(body,env,assign_atom(algebra,target,value))));
        reveal_with_fuel(reading,2);
    }
}
fn main(){}
