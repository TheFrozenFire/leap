//! Runtime scope-store interface and its formal contracts.
#[cfg(verus)]
use crate::dag::{
    self,
    syntax::{self, Tree},
};
#[cfg(verus)]
use vstd::prelude::*;

verified_items! {
    #[derive(Clone,Copy)]
    pub(crate) enum Shape {
        Bound(u32), Rigid(u32), App(u32,u32), Bind(bool,u32,u32),
        Let(u32,u32,u32), Proj(u32,u32,u32),
    }
}
#[cfg(not(verus))]
pub(crate) trait StoreView: Sized {}
#[cfg(verus)]
verus! {
    pub(crate) trait StoreView: Sized {
        type Payload;
        spec fn payloads(&self) -> IMap<u32,Self::Payload>;
        spec fn nodes(&self) -> Seq<dag::Cell>;
        spec fn auxiliary_invariant(&self) -> bool;
        spec fn arguments(&self) -> Seq<u32>;
    }
    pub open spec fn cell(shape:Shape) -> dag::Cell {
        match shape {
            Shape::Bound(i) => dag::Cell::Var(i as nat),
            Shape::Rigid(i) => dag::Cell::Atom(i),
            Shape::App(a,b) => dag::Cell::App(a as nat,b as nat),
            Shape::Bind(k,a,b) => dag::Cell::Bind(k,a as nat,b as nat),
            Shape::Let(a,v,b) => dag::Cell::Let(a as nat,v as nat,b as nat),
            Shape::Proj(n,i,a) => dag::Cell::Proj(n,i,a as nat),
        }
    }
    pub open spec fn expansion(shape:Shape,nodes:Seq<dag::Cell>) -> Tree {
        match shape {
            Shape::Bound(i) => Tree::Var(i as nat),
            Shape::Rigid(i) => Tree::Atom(i),
            Shape::App(a,b) => Tree::App(Box::new(dag::unfold(nodes,a as nat)),Box::new(dag::unfold(nodes,b as nat))),
            Shape::Bind(k,a,b) => Tree::Bind(k,Box::new(dag::unfold(nodes,a as nat)),Box::new(dag::unfold(nodes,b as nat))),
            Shape::Let(a,v,b) => Tree::Let(Box::new(dag::unfold(nodes,a as nat)),Box::new(dag::unfold(nodes,v as nat)),Box::new(dag::unfold(nodes,b as nat))),
            Shape::Proj(n,i,a) => Tree::Proj(n,i,Box::new(dag::unfold(nodes,a as nat))),
        }
    }
    pub open spec fn valid<S:StoreView>(store:&S) -> bool {
        dag::acyclic(store.nodes()) && store.nodes().len() <= u32::MAX as nat + 1
            && store.auxiliary_invariant()
            && (forall |i:int| 0 <= i < store.nodes().len() ==> match #[trigger] store.nodes()[i] {
                dag::Cell::Atom(key) => store.payloads().contains_key(key),
                _ => true,
            })
            && (forall |i:int| 0 <= i < store.arguments().len() ==> #[trigger] store.arguments()[i] < store.nodes().len())
    }
    pub open spec fn arguments_meaning(nodes:Seq<dag::Cell>,arguments:Seq<u32>) -> Seq<Tree> {
        arguments.map(|i:int,value:u32|dag::unfold(nodes,value as nat))
    }
    pub open spec fn abstract_entry(nodes:Seq<dag::Cell>,e:u32,target:u32,depth:u32,result:u32) -> bool {
        e < nodes.len() && result < nodes.len() && dag::unfold(nodes,result as nat)
            == crate::abstraction::abstract_atom(dag::unfold(nodes,e as nat),target,depth as nat)
    }
    pub open spec fn block_entry(nodes:Seq<dag::Cell>,arguments:Seq<u32>,e:u32,depth:u32,result:u32) -> bool {
        e < nodes.len() && result < nodes.len() && dag::unfold(nodes,result as nat)
            == syntax::substitute_block(dag::unfold(nodes,e as nat),arguments_meaning(nodes,arguments),depth as nat)
    }
    pub proof fn arguments_stable(old:Seq<dag::Cell>,new:Seq<dag::Cell>,arguments:Seq<u32>)
        requires dag::agrees(old,new,old.len()),
            forall |i:int| 0 <= i < arguments.len() ==> #[trigger] arguments[i] < old.len(),
        ensures arguments_meaning(old,arguments)==arguments_meaning(new,arguments),
    {
        assert forall |i:int| 0 <= i < arguments.len()
            implies arguments_meaning(old,arguments)[i]==arguments_meaning(new,arguments)[i] by {
            dag::unfold_prefix(old,new,old.len(),arguments[i] as nat);
        }
        assert(arguments_meaning(old,arguments) =~= arguments_meaning(new,arguments));
    }
    pub proof fn extension_transitive(a:Seq<dag::Cell>,b:Seq<dag::Cell>,c:Seq<dag::Cell>)
        requires dag::agrees(a,b,a.len()), dag::agrees(b,c,b.len()),
        ensures dag::agrees(a,c,a.len()),
    {
        assert forall |i:int| 0 <= i < a.len() implies a[i]==c[i] by {
            assert(a[i]==b[i]); assert(b[i]==c[i]);
        }
    }
    pub proof fn source_expansion(nodes:Seq<dag::Cell>,e:u32,shape:Shape)
        requires dag::acyclic(nodes), e < nodes.len(), cell(shape)==nodes[e as int],
        ensures dag::earlier(cell(shape),e as nat),
            dag::unfold(nodes,e as nat)==expansion(shape,nodes),
    {
        dag::acyclic_at(nodes,e as int);
        assert(dag::earlier(nodes[e as int],e as nat));
        reveal_with_fuel(dag::unfold,2);
        match shape {
            Shape::Bound(_) | Shape::Rigid(_) | Shape::App(_,_) | Shape::Bind(_,_,_)
                | Shape::Let(_,_,_) | Shape::Proj(_,_,_) => {},
        }
    }

}
verified_trait! {
    [pub trait Store: StoreView] {
fn shape(&self,e:u32) -> (result: Shape)
        [requires valid(self), e < self.nodes().len(),
            ensures cell(result)==self.nodes()[e as int]];
fn bound(&self,e:u32) -> (result: u64)
        [requires valid(self), e < self.nodes().len(),
            ensures result as nat == syntax::loose(dag::unfold(self.nodes(),e as nat))];
fn argument_count(&self) -> (result: usize)
        [requires valid(self), ensures result == self.arguments().len()];
fn argument(&self,index:usize) -> (result: u32)
        [requires valid(self), index < self.arguments().len(),
            ensures result == self.arguments()[index as int], result < self.nodes().len()];
fn cached_block(&self,e:u32,depth:u32) -> (result: Option<u32>)
        [requires valid(self), e < self.nodes().len(),
            ensures match result {
                None => true,
                Some(r) => block_entry(self.nodes(),self.arguments(),e,depth,r),
            }];
fn save_block(&mut self,e:u32,depth:u32,result:u32) -> (_done: ())
        [requires valid(self), block_entry(self.nodes(),self.arguments(),e,depth,result),
            ensures valid(final(self)), final(self).payloads()==old(self).payloads(), final(self).nodes()==old(self).nodes(),
                final(self).arguments()==old(self).arguments()];
fn cached_subst(&self,e:u32,value:u32,depth:u32) -> (result: Option<u32>)
        [requires valid(self), e < self.nodes().len(), value < self.nodes().len(),
            ensures match result {
                None => true,
                Some(r) => dag::cache_entry(self.nodes(),(e as nat,value as nat,depth as nat),r as nat),
            }];
fn save_subst(&mut self,e:u32,value:u32,depth:u32,result:u32) -> (_done: ())
        [requires valid(self), dag::cache_entry(self.nodes(),(e as nat,value as nat,depth as nat),result as nat),
            ensures valid(final(self)), final(self).payloads()==old(self).payloads(), final(self).nodes()==old(self).nodes(),
                final(self).arguments()==old(self).arguments()];
fn may_contain_atom(&self,e:u32,target:u32) -> (result: bool)
        [requires valid(self),e < self.nodes().len(),
            ensures !result ==> !crate::abstraction::has_atom(dag::unfold(self.nodes(),e as nat),target)];
fn cached_abstract(&self,e:u32,target:u32,depth:u32) -> (result: Option<u32>)
        [requires valid(self),e < self.nodes().len(),
            ensures match result {None=>true,Some(r)=>abstract_entry(self.nodes(),e,target,depth,r)}];
fn save_abstract(&mut self,e:u32,target:u32,depth:u32,result:u32) -> (_done: ())
        [requires valid(self),abstract_entry(self.nodes(),e,target,depth,result),
            ensures valid(final(self)),final(self).payloads()==old(self).payloads(),
                final(self).nodes()==old(self).nodes(),final(self).arguments()==old(self).arguments()];
fn intern(&mut self,shape:Shape) -> (result: Option<u32>)
        [requires valid(self), dag::earlier(cell(shape),self.nodes().len()),
            ensures valid(final(self)), final(self).payloads()==old(self).payloads(), final(self).arguments()==old(self).arguments(),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {
                    None => true,
                    Some(r) => r < final(self).nodes().len() &&
                        dag::unfold(final(self).nodes(),r as nat)==expansion(shape,old(self).nodes()),
                }];
    }
}
