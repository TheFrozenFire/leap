//! Owned scope storage; interning hits are validated against actual nodes.
#![allow(
    clippy::collapsible_if,
    clippy::question_mark,
    clippy::match_like_matches_macro
)]
use crate::{
    arena::Arena,
    expr_ast::Node,
    scope_store::{Shape, Store, StoreView},
    verified_cache::Cache,
    verified_interner::{HintBucket, Interner},
};
#[cfg(verus)]
use crate::{
    backend_model::*, cache_model, dag, factory_model, metadata_model, node_model, scope_store,
};
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    pub struct Storage {
        pub nodes:Arena<Node>,pub loose:Arena<u64>,pub free:Arena<u32>,pub polymorphic:Arena<bool>,
        pub hints:Interner<u64,HintBucket>,pub free_names:Cache,pub subst_cache:Cache,pub abstract_cache:Cache,
        pub block_cache:Cache,pub values:Vec<u32>,pub base_len:usize,
    }
}
#[cfg(not(verus))]
impl StoreView for Storage {}
#[cfg(verus)]
verus! {
    impl StoreView for Storage {
        type Payload=(Node,bool);
        open spec fn payloads(&self) -> IMap<u32,(Node,bool)> {payloads(self.nodes@,self.polymorphic@)}
        open spec fn nodes(&self) -> Seq<dag::Cell> {metadata_model::cells(self.nodes@)}
        open spec fn arguments(&self) -> Seq<u32> {self.values@}
        open spec fn auxiliary_invariant(&self) -> bool {
            self.nodes.wf() && self.loose.wf() && self.free.wf() && self.polymorphic.wf()
            && self.nodes@.len()==self.loose@.len() && self.nodes@.len()==self.free@.len()
            && self.nodes@.len()==self.polymorphic@.len()
            && (forall |i:int| 0<=i<self.values.len() ==> #[trigger] self.values@[i]<self.nodes@.len())
            && dag::exact_metadata(self.nodes(),self.loose@.map(|i:int,x:u64|x as nat))
            && metadata_model::exact_free(self.nodes@,self.free@.map(|i:int,x:u32|x as nat))
            && poly_safe(self.nodes@,self.polymorphic@)
            && free_named(self.nodes@,self.free_names@)
            && cache_model::consistent(self.subst_cache@,meanings(self.nodes(),self.values@,0))
            && cache_model::consistent(self.abstract_cache@,meanings(self.nodes(),self.values@,1))
            && cache_model::consistent(self.block_cache@,meanings(self.nodes(),self.values@,2))
        }
    }
}
verified_fn! {
    pub fn is_rigid(node:&Node) -> (result:bool)
    [ensures result==rigid(*node),]
    {match node {Node::Bound(_)|Node::App(..)|Node::Lam(..)|Node::Pi(..)|Node::Let(..)|Node::Proj(..)=>false,_=>true}}
}
verified_fn! {
    pub fn make_node(shape:Shape) -> (result:Option<Node>)
    [ensures match result {
        None=>matches!(shape,Shape::Rigid(_)),
        Some(node)=>!rigid(node) && (forall |i:nat| #[trigger] metadata_model::cell(node,i)==scope_store::cell(shape)),
    },]
    {
        match shape {
            Shape::Bound(i)=>Some(Node::Bound(i)),Shape::App(a,b)=>Some(Node::App(a,b)),
            Shape::Bind(true,a,b)=>Some(Node::Lam(a,b)),Shape::Bind(false,a,b)=>Some(Node::Pi(a,b)),
            Shape::Let(a,v,b)=>Some(Node::Let(a,v,b)),Shape::Proj(n,i,a)=>Some(Node::Proj(n,i,a)),
            Shape::Rigid(_)=>None,
        }
    }
}
verified_fn! {
    pub fn same_node(a:&Node,b:&Node) -> (result:bool)
    [ensures result ==> *a==*b,]
    {
        match (a,b) {
            (Node::Bound(a),Node::Bound(b))=>a==b,
            (Node::App(a,b),Node::App(c,d))|(Node::Lam(a,b),Node::Lam(c,d))|(Node::Pi(a,b),Node::Pi(c,d))=>a==c && b==d,
            (Node::Let(a,v,b),Node::Let(c,w,d))=>a==c && v==w && b==d,
            (Node::Proj(n,i,a),Node::Proj(m,j,b))=>n==m && i==j && a==b,
            _=>false,
        }
    }
}
verified_impl! {
    [impl Store for Storage] {
        fn shape(&self,e:u32) -> (result:Shape)
        []
        {crate::verified_metadata::shape(&self.nodes[e as usize],e)}
        fn bound(&self,e:u32) -> (result:u64)
        []
        {
            proof! {assert(self.loose@.map(|i:int,x:u64|x as nat)[e as int]==self.loose@[e as int] as nat);}
            self.loose[e as usize]
        }
        fn argument_count(&self) -> (result:usize)
        []
        {self.values.len()}
        fn argument(&self,index:usize) -> (result:u32)
        []
        {self.values[index]}
        fn may_contain_atom(&self,e:u32,target:u32) -> (result:bool)
        []
        {crate::verified_metadata::may_contain_free(&self.nodes,&self.free,e,target)}
        fn cached_subst(&self,e:u32,value:u32,depth:u32) -> (result:Option<u32>)
        []
        {
            let result=self.subst_cache.get(&(e,value,depth));
            proof! {if let Some(r)=result {
                cache_model::correct_hit(self.subst_cache@,meanings(self.nodes(),self.values@,0),(e,value,depth),r);
            }}
            result
        }
        fn save_subst(&mut self,e:u32,value:u32,depth:u32,result:u32) -> (_done:())
        []
        {
            if self.subst_cache.len()>1_000_000 {self.subst_cache.clear();}
            proof! {cache_model::correct_insert(self.subst_cache@,meanings(self.nodes(),self.values@,0),(e,value,depth),result);}
            self.subst_cache.insert((e,value,depth),result);
            proof! {
                assert(cache_model::consistent(self.subst_cache@,meanings(self.nodes(),self.values@,0)));
                assert(self.auxiliary_invariant());
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(dag::acyclic(self.nodes()));
                assert(self.nodes().len()<=u32::MAX as nat+1);
                assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<self.nodes().len() by {}
                assert(scope_store::valid(self));
            }
        }
        fn cached_abstract(&self,e:u32,target:u32,depth:u32) -> (result:Option<u32>)
        []
        {
            let result=self.abstract_cache.get(&(e,target,depth));
            proof! {if let Some(r)=result {
                cache_model::correct_hit(self.abstract_cache@,meanings(self.nodes(),self.values@,1),(e,target,depth),r);
            }}
            result
        }
        fn save_abstract(&mut self,e:u32,target:u32,depth:u32,result:u32) -> (_done:())
        []
        {
            proof! {cache_model::correct_insert(self.abstract_cache@,meanings(self.nodes(),self.values@,1),(e,target,depth),result);}
            self.abstract_cache.insert((e,target,depth),result);
            proof! {
                assert(cache_model::consistent(self.abstract_cache@,meanings(self.nodes(),self.values@,1)));
                assert(self.auxiliary_invariant());
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(dag::acyclic(self.nodes()));
                assert(self.nodes().len()<=u32::MAX as nat+1);
                assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<self.nodes().len() by {}
                assert(scope_store::valid(self));
            }
        }
        fn cached_block(&self,e:u32,depth:u32) -> (result:Option<u32>)
        []
        {
            let result=self.block_cache.get(&(e,0,depth));
            proof! {if let Some(r)=result {
                cache_model::correct_hit(self.block_cache@,meanings(self.nodes(),self.values@,2),(e,0,depth),r);
            }}
            result
        }
        fn save_block(&mut self,e:u32,depth:u32,result:u32) -> (_done:())
        []
        {
            proof! {cache_model::correct_insert(self.block_cache@,meanings(self.nodes(),self.values@,2),(e,0,depth),result);}
            self.block_cache.insert((e,0,depth),result);
        }
        fn intern(&mut self,shape:Shape) -> (result:Option<u32>)
        []
        {
            if let Shape::Rigid(key)=shape {
                return match self.nodes.try_get(key as usize) {
                    Some(node)=>if is_rigid(node) {Some(key)} else {None},None=>None,
                };
            }
            let Some(candidate)=make_node(shape) else {return None;};
            let hash=crate::verified_node_eq::fingerprint(&candidate);
            let include_base=self.base_len==0 || crate::verified_node_eq::children_before(&candidate,self.base_len);
            let mut phase=0usize;
            verified_while! { (phase<2) [invariant phase<=2,scope_store::valid(self),self.nodes@==old(self).nodes@,self.polymorphic@==old(self).polymorphic@,forall |i:nat| #[trigger] metadata_model::cell(candidate,i)==scope_store::cell(shape),decreases 2-phase,] {
                let mut bucket=if phase==0 {self.hints.get_local(&hash)} else if include_base {self.hints.get_base(&hash)} else {None};
                let mut remaining=self.nodes.len();
                verified_while! { (remaining>0) [invariant remaining<=self.nodes@.len(),scope_store::valid(self),self.nodes@==old(self).nodes@,self.polymorphic@==old(self).polymorphic@,forall |i:nat| #[trigger] metadata_model::cell(candidate,i)==scope_store::cell(shape),decreases remaining,] {
                let Some(found)=bucket else {break;};let index=found.id;
                if let Some(node)=self.nodes.try_get(index as usize) {
                    if same_node(node,&candidate) {
                        proof! {scope_store::source_expansion(self.nodes(),index,shape);}
                        return Some(index);
                    }
                }
                bucket=match &found.rest {Some(next)=>Some(&**next),None=>None};remaining-=1;
                }}
                phase+=1;
            }}
            let length=self.nodes.len();
            if length==usize::MAX || length>u32::MAX as usize {return None;}
            let hint=HintBucket::extend(self.hints.get_for_insert(&hash),length as u32);
            let Some((bound,atoms))=crate::verified_metadata::scopes(&self.loose,&self.free,&candidate) else {return None;};
            let flag=self.parameter_flag(&candidate,false);
            let _nodes=snapshot!(self.nodes@);
            let _cells=snapshot!(self.nodes());
            let _bounds=snapshot!(self.loose@.map(|i:int,x:u64|x as nat));
            let _free=snapshot!(self.free@.map(|i:int,x:u32|x as nat));
            let _flags=snapshot!(self.polymorphic@);
            let _node=snapshot!(candidate);
            let index=length as u32;
            proof! {assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<_cells@.len() by {}}
            self.nodes.push(candidate);
            self.loose.push(bound);
            self.free.push(atoms);
            // Non-rigid nodes inherit the disjunction of their child flags.
            self.polymorphic.push(flag);
            self.hints.insert(hash,hint);
            proof! {
                assert(self.loose@.map(|i:int,x:u64|x as nat) =~= _bounds@.push(bound as nat));
                assert(self.free@.map(|i:int,x:u32|x as nat) =~= _free@.push(atoms as nat));
                metadata_model::cells_push(_nodes@,_node@);
                assert(self.nodes()==_cells@.push(scope_store::cell(shape)));
                dag::append_preserves_acyclicity(_cells@,scope_store::cell(shape));
                dag::append_metadata(_cells@,_bounds@,scope_store::cell(shape));
                metadata_model::append_free(_nodes@,_free@,_node@);
                payloads_append(_nodes@,_flags@,_node@,flag);
                poly_append_step(_nodes@,_flags@,_node@,false);
                free_named_append(_nodes@,self.free_names@,_node@);
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(dag::agrees(_cells@,self.nodes(),_cells@.len()));
                cache_extension(self.subst_cache@,_cells@,self.nodes(),self.values@,0);
                cache_extension(self.abstract_cache@,_cells@,self.nodes(),self.values@,1);
                cache_extension(self.block_cache@,_cells@,self.nodes(),self.values@,2);
                assert(dag::acyclic(self.nodes()));
                assert(self.nodes().len()<=u32::MAX as nat+1);
                assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<self.nodes().len() by {}
                assert(scope_store::valid(self));
                reveal_with_fuel(dag::unfold,2);
                match shape {
                    Shape::App(a,b)|Shape::Bind(_,a,b)=>{
                        dag::append_preserves_meaning(_cells@,scope_store::cell(shape),a as nat);
                        dag::append_preserves_meaning(_cells@,scope_store::cell(shape),b as nat);
                    },
                    Shape::Let(a,v,b)=>{
                        dag::append_preserves_meaning(_cells@,scope_store::cell(shape),a as nat);
                        dag::append_preserves_meaning(_cells@,scope_store::cell(shape),v as nat);
                        dag::append_preserves_meaning(_cells@,scope_store::cell(shape),b as nat);
                    },
                    Shape::Proj(_,_,a)=>{dag::append_preserves_meaning(_cells@,scope_store::cell(shape),a as nat);},
                    _=>{},
                }
            }
            Some(index)
        }
    }
}
verified_impl! {
    [impl Storage] {
        pub fn empty() -> (result:Self)
        [ensures scope_store::valid(&result),result.nodes@.len()==0,]
        {
            Self {nodes:Arena::default(),loose:Arena::default(),free:Arena::default(),polymorphic:Arena::default(),
                hints:Interner::default(),free_names:Cache::default(),subst_cache:Cache::default(),abstract_cache:Cache::default(),
                block_cache:Cache::default(),values:Vec::new(),base_len:0}
        }
    }
}
verified_impl! {
    [impl Default for Storage] {
        fn default() -> (result:Self)
        [ensures scope_store::valid(&result),result.nodes@.len()==0,]
        {Self::empty()}
    }
}
verified_impl! {
    [impl Storage] {
        pub fn set_arguments(&mut self,values:Vec<u32>) -> (_done:())
        [requires scope_store::valid(self),forall |i:int| 0<=i<values.len() ==> #[trigger] values@[i]<self.nodes@.len(),
            ensures scope_store::valid(final(self)),final(self).nodes@==old(self).nodes@,
                final(self).loose@==old(self).loose@,final(self).free@==old(self).free@,
                final(self).polymorphic@==old(self).polymorphic@,final(self).values@==values@,]
        {
            if crate::verified_node_eq::same_indices(self.values.as_slice(),values.as_slice()) {return;}
            let _args=snapshot!(self.values@);
            self.block_cache.clear();
            self.values=values;
            proof! {
                assert forall |key:(u32,u32,u32),result:u32| #[trigger] meanings(self.nodes(),_args@,0)(key,result)
                    implies meanings(self.nodes(),self.values@,0)(key,result) by {}
                cache_model::strengthen(self.subst_cache@,meanings(self.nodes(),_args@,0),meanings(self.nodes(),self.values@,0));
                assert forall |key:(u32,u32,u32),result:u32| #[trigger] meanings(self.nodes(),_args@,1)(key,result)
                    implies meanings(self.nodes(),self.values@,1)(key,result) by {}
                cache_model::strengthen(self.abstract_cache@,meanings(self.nodes(),_args@,1),meanings(self.nodes(),self.values@,1));
                payloads_valid(self.nodes@,self.polymorphic@);
            }
        }
    }
}
verified_impl! {
    [impl Storage] {
        pub fn single(&mut self,e:u32,value:u32,depth:u32) -> (result:Option<u32>)
        [requires scope_store::valid(self),e<self.nodes().len(),value<self.nodes().len(),
            ensures scope_store::valid(final(self)),final(self).payloads()==old(self).payloads(),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>true,Some(r)=>r<final(self).nodes().len()
                    && dag::unfold(final(self).nodes(),r as nat)==dag::syntax::substitute_at(
                        dag::unfold(old(self).nodes(),e as nat),dag::unfold(old(self).nodes(),value as nat),depth as nat)},]
        {
            crate::verified_scope_engine::subst(self,e,value,depth)
        }
        pub fn many(&mut self,e:u32,values:Vec<u32>) -> (result:Option<u32>)
        [requires scope_store::valid(self),e<self.nodes().len(),
            forall |i:int| 0<=i<values.len() ==> #[trigger] values@[i]<self.nodes().len(),
            ensures scope_store::valid(final(self)),final(self).payloads()==old(self).payloads(),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>true,Some(r)=>r<final(self).nodes().len()
                    && dag::unfold(final(self).nodes(),r as nat)==dag::syntax::substitute_block(
                        dag::unfold(old(self).nodes(),e as nat),scope_store::arguments_meaning(old(self).nodes(),values@),0)},]
        {
            if values.is_empty() {
                proof! {assert(scope_store::arguments_meaning(self.nodes(),values@) =~= Seq::<dag::syntax::Tree>::empty());dag::syntax::empty_block_identity(dag::unfold(self.nodes(),e as nat),0);}
                return Some(e);
            }
            if self.bound(e)==0 {
                proof! {dag::syntax::closed_block_identity(dag::unfold(self.nodes(),e as nat),scope_store::arguments_meaning(self.nodes(),values@),0);}
                return Some(e);
            }
            if self.bound(e)==1 {
                let value=values[values.len()-1];
                let _nodes=snapshot!(self.nodes());
                proof! {dag::syntax::singleton_scope_block(dag::unfold(self.nodes(),e as nat),scope_store::arguments_meaning(self.nodes(),values@),0);
                    assert(scope_store::arguments_meaning(self.nodes(),values@).last()==dag::unfold(self.nodes(),value as nat));}
                return self.single(e,value,0);
            }
            self.set_arguments(values);
            crate::verified_scope_engine::block(self,e,0)
        }
        pub fn close(&mut self,e:u32,target:u32,depth:u32) -> (result:Option<u32>)
        [requires scope_store::valid(self),e<self.nodes().len(),
            ensures scope_store::valid(final(self)),final(self).payloads()==old(self).payloads(),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>true,Some(r)=>r<final(self).nodes().len()
                    && dag::unfold(final(self).nodes(),r as nat)==crate::abstraction::abstract_atom(
                        dag::unfold(old(self).nodes(),e as nat),target,depth as nat)},]
        {
            crate::verified_scope_engine::close_atom(self,e,target,depth)
        }
    }
}
verified_impl! {
    [impl Storage] {
        pub fn free_variable(&mut self,var:u32) -> (result:Option<u32>)
        [requires scope_store::valid(self),
            ensures scope_store::valid(final(self)), factory_model::extension(old(self).nodes@,final(self).nodes@,old(self).polymorphic@,final(self).polymorphic@,result),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>final(self).nodes@==old(self).nodes@,
                    Some(r)=>r<final(self).nodes@.len() && final(self).nodes@[r as int]==Node::Free(var)},]
        {
            proof! {factory_model::extension_same(self.nodes@,self.polymorphic@);} if let Some(index)=self.free_names.get(&(var,0,0)) {
                if let Some(Node::Free(found))=self.nodes.try_get(index as usize) {
                    if *found==var {return Some(index);}
                }
            }
            proof! {
                assert(!resolves_free(self.nodes@,self.free_names@,var));
                absent_free(self.nodes@,self.free_names@,var);
            }
            let Some(atoms)=var.checked_add(1) else {return None;};
            let length=self.nodes.len();
            if length==usize::MAX || length>u32::MAX as usize {return None;}
            let _nodes=snapshot!(self.nodes@);
            let _cells=snapshot!(self.nodes());
            let _bounds=snapshot!(self.loose@.map(|i:int,x:u64|x as nat));
            let _free=snapshot!(self.free@.map(|i:int,x:u32|x as nat));
            let _flags=snapshot!(self.polymorphic@);
            let _names=snapshot!(self.free_names@);
            let index=length as u32;
            proof! {assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<_cells@.len() by {}}
            self.nodes.push(Node::Free(var));
            self.loose.push(0);
            self.free.push(atoms);
            self.polymorphic.push(false);
            self.free_names.insert((var,0,0),index);
            proof! {
                let new=metadata_model::cell(Node::Free(var),length as nat);
                assert(self.loose@.map(|i:int,x:u64|x as nat) =~= _bounds@.push(0));
                assert(self.free@.map(|i:int,x:u32|x as nat) =~= _free@.push(atoms as nat));
                metadata_model::cells_push(_nodes@,Node::Free(var));
                assert(self.nodes()==_cells@.push(new));
                dag::append_preserves_acyclicity(_cells@,new);
                dag::append_metadata(_cells@,_bounds@,new);
                metadata_model::append_free(_nodes@,_free@,Node::Free(var));
                free_poly_append(_nodes@,_flags@,var);
                free_named_new(_nodes@,_names@,var);
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(dag::agrees(_cells@,self.nodes(),_cells@.len()));
                cache_extension(self.subst_cache@,_cells@,self.nodes(),self.values@,0);
                cache_extension(self.abstract_cache@,_cells@,self.nodes(),self.values@,1);
                cache_extension(self.block_cache@,_cells@,self.nodes(),self.values@,2); factory_model::extension_push(_nodes@,_flags@,Node::Free(var),false);
            }
            Some(index)
        }
    }
}
verified_impl! {
    [impl Storage] {
        fn parameter_flag(&self,node:&Node,leaf:bool) -> (result:bool)
        [requires scope_store::valid(self),dag::earlier(metadata_model::cell(*node,self.nodes@.len()),self.nodes@.len()),
            ensures result==poly_step(self.polymorphic@,*node,leaf),]
        {
            match node {
                Node::Sort(_)|Node::Const(..)=>leaf,
                Node::App(a,b)|Node::Lam(a,b)|Node::Pi(a,b)=>self.polymorphic[*a as usize]||self.polymorphic[*b as usize],
                Node::Let(a,v,b)=>self.polymorphic[*a as usize]||self.polymorphic[*v as usize]||self.polymorphic[*b as usize],
                Node::Proj(_,_,a)=>self.polymorphic[*a as usize],_=>false,
            }
        }
        fn node(&mut self,node:Node,leaf:bool,use_hints:bool) -> (result:Option<u32>)
        [requires scope_store::valid(self),
            ensures scope_store::valid(final(self)), factory_model::extension(old(self).nodes@,final(self).nodes@,old(self).polymorphic@,final(self).polymorphic@,result),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>final(self).nodes@==old(self).nodes@,
                    Some(r)=>r<final(self).nodes@.len() && node_model::description(final(self).nodes@[r as int])==node_model::description(node)
                        && (leaf && matches!(node,Node::Sort(_)|Node::Const(..)) ==> final(self).polymorphic@[r as int])},]
        {
            proof! {factory_model::extension_same(self.nodes@,self.polymorphic@);} if let Node::Free(var)=&node {return self.free_variable(*var);}
            if !crate::verified_node_eq::children_before(&node,self.nodes.len()) {return None;}
            let hash=if use_hints {crate::verified_node_eq::fingerprint(&node)} else {0};
            let include_base=self.base_len==0 || crate::verified_node_eq::children_before(&node,self.base_len);
            let mut phase=if use_hints {0usize} else {2usize};
            verified_while! { (phase<2) [invariant phase<=2,scope_store::valid(self),self.nodes@==old(self).nodes@,self.polymorphic@==old(self).polymorphic@,decreases 2-phase,] {
                let mut bucket=if phase==0 {self.hints.get_local(&hash)} else if include_base {self.hints.get_base(&hash)} else {None};
                let mut remaining=self.nodes.len();
                verified_while! { (remaining>0) [invariant remaining<=self.nodes@.len(),scope_store::valid(self),self.nodes@==old(self).nodes@,self.polymorphic@==old(self).polymorphic@,decreases remaining,] {
                let Some(found)=bucket else {break;};let index=found.id;
                if let Some(old)=self.nodes.try_get(index as usize) {
                    let respects=match &node {
                        Node::Sort(_)|Node::Const(..)=>!leaf || self.polymorphic[index as usize],_=>true,
                    };
                    if crate::verified_node_eq::same(old,&node) && respects {proof! {factory_model::extension_same(self.nodes@,self.polymorphic@);} return Some(index);}
                }
                bucket=match &found.rest {Some(next)=>Some(&**next),None=>None};remaining-=1;
                }}
                phase+=1;
            }}
            let length=self.nodes.len();
            if length==usize::MAX || length>u32::MAX as usize {return None;}
            proof! {assert(dag::earlier(metadata_model::cell(node,length as nat),length as nat));}
            let Some((bound,atoms))=crate::verified_metadata::scopes(&self.loose,&self.free,&node) else {return None;};
            let flag=self.parameter_flag(&node,leaf);
            let hint=if use_hints {Some(HintBucket::extend(self.hints.get_for_insert(&hash),length as u32))} else {None};
            let _node=snapshot!(node);
            let _nodes=snapshot!(self.nodes@);
            let _cells=snapshot!(self.nodes());
            let _bounds=snapshot!(self.loose@.map(|i:int,x:u64|x as nat));
            let _free=snapshot!(self.free@.map(|i:int,x:u32|x as nat));
            let _flags=snapshot!(self.polymorphic@);
            let index=length as u32;
            proof! {assert forall |i:int| 0<=i<self.values.len() implies #[trigger] self.values@[i]<_cells@.len() by {}}
            self.nodes.push(node);
            self.loose.push(bound);
            self.free.push(atoms);
            self.polymorphic.push(flag);
            if let Some(hint)=hint {self.hints.insert(hash,hint);}
            proof! {
                let new=metadata_model::cell(_node@,length as nat);
                assert(self.loose@.map(|i:int,x:u64|x as nat) =~= _bounds@.push(bound as nat));
                assert(self.free@.map(|i:int,x:u32|x as nat) =~= _free@.push(atoms as nat));
                metadata_model::cells_push(_nodes@,_node@);
                assert(self.nodes()==_cells@.push(new));
                dag::append_preserves_acyclicity(_cells@,new);
                dag::append_metadata(_cells@,_bounds@,new);
                metadata_model::append_free(_nodes@,_free@,_node@);
                poly_append_step(_nodes@,_flags@,_node@,leaf);
                free_named_append(_nodes@,self.free_names@,_node@);
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(dag::agrees(_cells@,self.nodes(),_cells@.len()));
                cache_extension(self.subst_cache@,_cells@,self.nodes(),self.values@,0);
                cache_extension(self.abstract_cache@,_cells@,self.nodes(),self.values@,1);
                cache_extension(self.block_cache@,_cells@,self.nodes(),self.values@,2); factory_model::extension_push(_nodes@,_flags@,_node@,flag);
            }
            Some(index)
        }
    }
}
verified_impl! {
    [impl Storage] {
        pub fn construct(&mut self,node:Node,levels:&Arena<crate::level_ast::Univ>) -> (result:Option<u32>)
        [requires scope_store::valid(self),
            ensures scope_store::valid(final(self)), (factory_model::monomorphic_leaves(old(self).nodes@,old(self).polymorphic@,levels@) ==> factory_model::monomorphic_leaves(final(self).nodes@,final(self).polymorphic@,levels@)), factory_model::extension(old(self).nodes@,final(self).nodes@,old(self).polymorphic@,final(self).polymorphic@,result),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>final(self).nodes@==old(self).nodes@,
                    Some(r)=>r<final(self).nodes@.len() && node_model::description(final(self).nodes@[r as int])==node_model::description(node)
                        && (!final(self).polymorphic@[r as int] ==> factory_model::leaf_scoped(final(self).nodes@[r as int],levels@))},]
        {
            let leaf=crate::verified_leaf_scope::parameters(&node,levels);
            let _node=snapshot!(node); let _before_nodes=snapshot!(self.nodes@); let _before_flags=snapshot!(self.polymorphic@);
            let result=self.node(node,leaf,true);
            proof! {if let Some(index)=result {
                if !self.polymorphic@[index as int] {
                    assert(!leaf);
                    factory_model::description_scoped(self.nodes@[index as int],_node@,levels@);
                }
            } if factory_model::monomorphic_leaves(_before_nodes@,_before_flags@,levels@) {factory_model::preserves_leaves(_before_nodes@,self.nodes@,_before_flags@,self.polymorphic@,levels@,result);} }
            result
        }
        pub fn import(&mut self,node:Node,levels:&Arena<crate::level_ast::Univ>) -> (result:Option<u32>)
        [requires scope_store::valid(self),
            ensures scope_store::valid(final(self)), (factory_model::monomorphic_leaves(old(self).nodes@,old(self).polymorphic@,levels@) ==> factory_model::monomorphic_leaves(final(self).nodes@,final(self).polymorphic@,levels@)), factory_model::extension(old(self).nodes@,final(self).nodes@,old(self).polymorphic@,final(self).polymorphic@,result),
                dag::agrees(old(self).nodes(),final(self).nodes(),old(self).nodes().len()),
                match result {None=>final(self).nodes@==old(self).nodes@,
                    Some(r)=>r<final(self).nodes@.len() && node_model::description(final(self).nodes@[r as int])==node_model::description(node)
                        && (!final(self).polymorphic@[r as int] ==> factory_model::leaf_scoped(final(self).nodes@[r as int],levels@))},]
        {
            let leaf=crate::verified_leaf_scope::parameters(&node,levels);
            let _node=snapshot!(node); let _before_nodes=snapshot!(self.nodes@); let _before_flags=snapshot!(self.polymorphic@);
            let hints=matches!(node,Node::Bound(_)|Node::Sort(_)|Node::Const(..)|Node::Nat(_)|Node::Str(_));
            let result=self.node(node,leaf,hints);
            proof! {if let Some(index)=result {
                if !self.polymorphic@[index as int] {
                    assert(!leaf);
                    factory_model::description_scoped(self.nodes@[index as int],_node@,levels@);
                }
            } if factory_model::monomorphic_leaves(_before_nodes@,_before_flags@,levels@) {factory_model::preserves_leaves(_before_nodes@,self.nodes@,_before_flags@,self.polymorphic@,levels@,result);} }
            result
        }
    }
}

verified_impl! {
    [impl Storage] {
        pub fn freeze(&mut self) -> (result:bool)
        [requires scope_store::valid(self),
            ensures scope_store::valid(final(self)),final(self).nodes@==old(self).nodes@,
                final(self).loose@==old(self).loose@,final(self).free@==old(self).free@,final(self).polymorphic@==old(self).polymorphic@,
                result ==> final(self).nodes.frozen() && final(self).loose.frozen() && final(self).free.frozen() && final(self).polymorphic.frozen() && final(self).hints.frozen(),]
        {
            self.nodes.freeze() && self.loose.freeze() && self.free.freeze() && self.polymorphic.freeze() && self.hints.freeze()
        }
        pub fn fork(&self) -> (result:Self)
        [requires scope_store::valid(self),self.nodes.frozen(),self.loose.frozen(),self.free.frozen(),self.polymorphic.frozen(),self.hints.frozen(),
            ensures scope_store::valid(&result),result.nodes@==self.nodes@,result.loose@==self.loose@,
                result.free@==self.free@,result.polymorphic@==self.polymorphic@,result.free_names@==self.free_names@,]
        {
            Self {nodes:self.nodes.fork(),loose:self.loose.fork(),free:self.free.fork(),polymorphic:self.polymorphic.fork(),
                hints:self.hints.fork(),free_names:self.free_names.fork(),subst_cache:Cache::default(),abstract_cache:Cache::default(),
                block_cache:Cache::default(),values:Vec::new(),base_len:self.nodes.len()}
        }
        pub fn rewind(&mut self,length:usize) -> (result:bool)
        [requires scope_store::valid(self),length<=self.nodes@.len(),
            ensures result ==> scope_store::valid(final(self)) && final(self).nodes@==old(self).nodes@.take(length as int) && final(self).polymorphic@==old(self).polymorphic@.take(length as int)
                && dag::agrees(old(self).nodes(),final(self).nodes(),length as nat),]
        {
            let _nodes=snapshot!(self.nodes@);
            let _bounds=snapshot!(self.loose@);
            let _free=snapshot!(self.free@);
            let _flags=snapshot!(self.polymorphic@);
            self.subst_cache.release();self.abstract_cache.release();self.block_cache.release();self.values.clear();
            if self.base_len>0 && length==self.base_len {
                if !self.nodes.truncate(length) {return false;}
                if !self.loose.truncate(length) {return false;}
                if !self.free.truncate(length) {return false;}
                if !self.polymorphic.truncate(length) {return false;}
                self.hints.clear_local();
                proof! {
                retained_invariant(_nodes@,_bounds@,_free@,_flags@,self.free_names@,length as nat);
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(self.nodes().len()<=u32::MAX as nat+1);
                assert(dag::agrees(metadata_model::cells(_nodes@),self.nodes(),length as nat));
            }
                return true;
            }
            let Some(mut removed)=self.nodes.drain_from(length) else {return false;};
            if !self.loose.truncate(length) {return false;}
            if !self.free.truncate(length) {return false;}
            if !self.polymorphic.truncate(length) {return false;}
            verified_while! { (!removed.is_empty()) [
                invariant self.nodes.wf(),self.loose.wf(),self.free.wf(),self.polymorphic.wf(),
                    self.nodes@==_nodes@.take(length as int),self.loose@==_bounds@.take(length as int),
                    self.free@==_free@.take(length as int),self.polymorphic@==_flags@.take(length as int),
                    self.values@.len()==0,self.subst_cache@.is_empty(),self.abstract_cache@.is_empty(),self.block_cache@.is_empty(),
                decreases removed.len(), ]
            {
                let node=removed.pop().unwrap();let hash=crate::verified_node_eq::fingerprint(&node);
                let retained=match self.hints.get(&hash) {Some(bucket)=>bucket.below(length,usize::MAX),None=>None};
                match retained {Some(bucket)=>self.hints.insert(hash,bucket),None=>{let _ignored=self.hints.remove(&hash);}}
            }}
            proof! {
                retained_invariant(_nodes@,_bounds@,_free@,_flags@,self.free_names@,length as nat);
                payloads_valid(self.nodes@,self.polymorphic@);
                assert(self.nodes().len()<=u32::MAX as nat+1);
                assert(dag::agrees(metadata_model::cells(_nodes@),self.nodes(),length as nat));
            }
            true
        }
    }
}
