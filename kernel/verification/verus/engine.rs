//! Executable traversal proof and concrete non-caching vector backend.
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
#[path="dag.rs"]
mod dag;
#[path="abstraction.rs"]
mod abstraction;
#[path="scope.rs"]
mod verified_scope;
#[path="../../src/scope_store.rs"]
mod scope_store;
#[path="../../src/verified_scope_engine.rs"]
mod verified_scope_engine;
use scope_store::*;
use dag::syntax::{self,Tree};
use verified_scope as indices;
verus! {
    pub open spec fn cell_sequence(nodes:Seq<Shape>) -> Seq<dag::Cell> {
        nodes.map(|i:int,shape:Shape|cell(shape))
    }
    pub proof fn new_node_expansion(nodes:Seq<dag::Cell>,shape:Shape)
        requires dag::earlier(cell(shape),nodes.len()),
        ensures dag::unfold(nodes.push(cell(shape)),nodes.len()) == expansion(shape,nodes),
    {
        reveal_with_fuel(dag::unfold,2);
        match shape {
            Shape::Bound(_) | Shape::Rigid(_) => {},
            Shape::App(a,b) | Shape::Bind(_,a,b) => {
                dag::append_preserves_meaning(nodes,cell(shape),a as nat);
                dag::append_preserves_meaning(nodes,cell(shape),b as nat);
            },
            Shape::Let(a,v,b) => {
                dag::append_preserves_meaning(nodes,cell(shape),a as nat);
                dag::append_preserves_meaning(nodes,cell(shape),v as nat);
                dag::append_preserves_meaning(nodes,cell(shape),b as nat);
            },
            Shape::Proj(_,_,a) => { dag::append_preserves_meaning(nodes,cell(shape),a as nat); },
        }
    }
    pub fn bound_at(nodes:&Vec<Shape>,e:u32) -> (result:u64)
        requires dag::acyclic(cell_sequence(nodes@)), e < nodes.len(),
        ensures result as nat == syntax::loose(dag::unfold(cell_sequence(nodes@),e as nat)),
        decreases e,
    {
        let shape=nodes[e as usize];
        proof { source_expansion(cell_sequence(nodes@),e,shape); }
        let result=match shape {
            Shape::Bound(i) => indices::variable_bound(i),
            Shape::Rigid(_) => 0,
            Shape::App(a,b) => {
                let x=bound_at(nodes,a); let y=bound_at(nodes,b);
                indices::scope_join(x,y)
            },
            Shape::Bind(_,a,b) => {
                let x=bound_at(nodes,a); let y=bound_at(nodes,b);
                indices::binder_bound(x,y)
            },
            Shape::Let(a,v,b) => {
                let x=bound_at(nodes,a); let z=bound_at(nodes,v); let y=bound_at(nodes,b);
                indices::let_bound(x,z,y)
            },
            Shape::Proj(_,_,a) => bound_at(nodes,a),
        };
        proof { reveal_with_fuel(syntax::loose,2); }
        result
    }
    pub struct VectorStore { storage:Vec<Shape>, arguments:Vec<u32> }
    impl StoreView for VectorStore {
        type Payload=u32;
        open spec fn payloads(&self) -> IMap<u32,u32> { IMap::new(|key:u32|true,|key:u32|key) }
        closed spec fn nodes(&self) -> Seq<dag::Cell> { cell_sequence(self.storage@) }
        open spec fn auxiliary_invariant(&self) -> bool { true }
        closed spec fn arguments(&self) -> Seq<u32> { self.arguments@ }
    }
    impl Store for VectorStore {
        fn shape(&self,e:u32) -> (result:Shape) { self.storage[e as usize] }
        fn bound(&self,e:u32) -> (result:u64) { bound_at(&self.storage,e) }
        fn argument_count(&self) -> (result:usize) { self.arguments.len() }
        fn argument(&self,index:usize) -> (result:u32) { self.arguments[index] }
        fn may_contain_atom(&self,e:u32,target:u32) -> (result:bool) { true }
        fn cached_abstract(&self,e:u32,target:u32,depth:u32) -> (result:Option<u32>) { None }
        fn save_abstract(&mut self,e:u32,target:u32,depth:u32,result:u32) {}
        fn cached_block(&self,e:u32,depth:u32) -> (result:Option<u32>) { None }
        fn save_block(&mut self,e:u32,depth:u32,result:u32) {}
        fn cached_subst(&self,e:u32,value:u32,depth:u32) -> (result:Option<u32>) { None }
        fn save_subst(&mut self,e:u32,value:u32,depth:u32,result:u32) {}
        fn intern(&mut self,shape:Shape) -> (result:Option<u32>)
            ensures
                result.is_some() <==> old(self).nodes().len() < usize::MAX
                    && old(self).nodes().len() <= u32::MAX,
                match result {
                    Some(index) => index as nat == old(self).nodes().len()
                        && final(self).nodes()==old(self).nodes().push(cell(shape)),
                    None => final(self).nodes()==old(self).nodes(),
                },
        {
            if self.storage.len()==usize::MAX || self.storage.len() > u32::MAX as usize { return None; }
            let index=self.storage.len() as u32;
            let ghost before=self.nodes();
            let ghost arguments=self.arguments();
            self.storage.push(shape);
            proof {
                assert(self.nodes() =~= before.push(cell(shape)));
                assert(self.arguments()==arguments);
                assert forall |i:int| 0 <= i < self.arguments().len()
                    implies #[trigger] self.arguments()[i] < self.nodes().len() by {
                    assert(arguments[i] < before.len());
                }
                dag::append_preserves_acyclicity(before,cell(shape));
                new_node_expansion(before,shape);
                assert(dag::agrees(before,self.nodes(),before.len()));
            }
            Some(index)
        }
    }
    impl VectorStore {
        pub fn set_arguments(&mut self,arguments:Vec<u32>)
            requires valid(self), forall |i:int| 0 <= i < arguments.len()
                ==> #[trigger] arguments@[i] < self.nodes().len(),
            ensures valid(final(self)), final(self).nodes()==old(self).nodes(),
                final(self).arguments()==arguments@,
        { self.arguments=arguments; }
        pub fn variable(value:u32) -> (result:Self)
            ensures valid(&result), result.nodes().len()==1,
                dag::unfold(result.nodes(),0)==Tree::Var(value as nat),
        {
            let mut store=Self::new();
            let Some(index)=store.intern(Shape::Bound(value)) else { assert(false); return store; };
            store
        }
        pub fn new() -> (result:Self)
            ensures valid(&result), result.nodes().len()==0,
        { Self {storage:Vec::new(),arguments:Vec::new()} }
    }

}
fn main() {}
