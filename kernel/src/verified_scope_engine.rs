//! Shared executable lifting and substitution traversal.
use crate::scope_store::{Shape, Store};
use crate::verified_scope as indices;
#[cfg(verus)]
use crate::{dag, dag::syntax, scope_store::*};
#[cfg(verus)]
use vstd::prelude::*;

verified_generic_fn! {
pub(crate) fn shift<S:Store>(store:&mut S,e:u32,cutoff:u32,amount:u32) -> (result:Option<u32>)
[requires valid(store), e < store.nodes().len(),
        ensures valid(final(store)), final(store).payloads()==old(store).payloads(), final(store).arguments()==old(store).arguments(),
            dag::agrees(old(store).nodes(),final(store).nodes(),old(store).nodes().len()),
            match result {
                None => true,
                Some(r) => r < final(store).nodes().len() &&
                    dag::unfold(final(store).nodes(),r as nat)==syntax::rename(
                        dag::unfold(old(store).nodes(),e as nat),syntax::offset(cutoff as nat,amount as nat)),
            },
        decreases e,]
{
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("scope", e);
        let _before = snapshot!(store.nodes());
        if amount==0 || store.bound(e) <= u64::from(cutoff) {
            proof! {
                if amount==0 { assert(syntax::offset(cutoff as nat,0) =~= syntax::identity());
                    syntax::renaming_identity(dag::unfold(_before@,e as nat)); }
                else { syntax::closed_shift_identity(dag::unfold(_before@,e as nat),cutoff as nat,amount as nat); }
            }
            return Some(e);
        }
        let node=store.shape(e);
        proof! { source_expansion(_before@,e,node); }
        let rebuilt=match node {
            Shape::Bound(i) => {
                let shifted=indices::shifted_index(i,cutoff,amount);
                let j=shifted?;
                Shape::Bound(j)
            },
            Shape::Rigid(_) => { return Some(e); },
            Shape::App(a,b) => {
                let x=shift(store,a,cutoff,amount)?;
                let _middle = snapshot!(store.nodes());
                let y=shift(store,b,cutoff,amount)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::App(x,y)
            },
            Shape::Bind(k,a,b) => {
                let next=cutoff.checked_add(1)?;
                let x=shift(store,a,cutoff,amount)?;
                let _middle = snapshot!(store.nodes());
                let y=shift(store,b,next,amount)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                    syntax::lifted_offset(cutoff as nat,amount as nat);
                }
                Shape::Bind(k,x,y)
            },
            Shape::Let(a,v,b) => {
                let next=cutoff.checked_add(1)?;
                let x=shift(store,a,cutoff,amount)?;
                let _first = snapshot!(store.nodes());
                let z=shift(store,v,cutoff,amount)?;
                let _second = snapshot!(store.nodes());
                let y=shift(store,b,next,amount)?;
                proof! {
                    extension_transitive(_before@,_first@,_second@);
                    extension_transitive(_first@,_second@,store.nodes());
                    extension_transitive(_before@,_second@,store.nodes());
                    dag::unfold_prefix(_before@,_first@,_before@.len(),v as nat);
                    dag::unfold_prefix(_before@,_second@,_before@.len(),b as nat);
                    dag::unfold_prefix(_first@,store.nodes(),_first@.len(),x as nat);
                    dag::unfold_prefix(_second@,store.nodes(),_second@.len(),z as nat);
                    syntax::lifted_offset(cutoff as nat,amount as nat);
                }
                Shape::Let(x,z,y)
            },
            Shape::Proj(n,i,a) => {
                let x=shift(store,a,cutoff,amount)?;
                Shape::Proj(n,i,x)
            },
        };
        let _after = snapshot!(store.nodes());
        proof! {
            reveal_with_fuel(syntax::rename,2);
            assert(expansion(rebuilt,_after@)==syntax::rename(
                dag::unfold(_before@,e as nat),syntax::offset(cutoff as nat,amount as nat)));
        }
        let r=store.intern(rebuilt)?;
        proof! { extension_transitive(_before@,_after@,store.nodes()); }
        Some(r)
    }
}

verified_generic_fn! {
#[cfg_attr(verus,verifier::rlimit(20))]
    pub(crate) fn subst<S:Store>(store:&mut S,e:u32,value:u32,depth:u32) -> (result:Option<u32>)
[requires valid(store), e < store.nodes().len(), value < store.nodes().len(),
        ensures valid(final(store)), final(store).payloads()==old(store).payloads(), final(store).arguments()==old(store).arguments(),
            dag::agrees(old(store).nodes(),final(store).nodes(),old(store).nodes().len()),
            match result {
                None => true,
                Some(r) => r < final(store).nodes().len() &&
                    dag::unfold(final(store).nodes(),r as nat)==syntax::substitute_at(
                        dag::unfold(old(store).nodes(),e as nat),dag::unfold(old(store).nodes(),value as nat),depth as nat),
            },
        decreases e,]
{
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("scope", e);
        let _before = snapshot!(store.nodes());
        if store.bound(e) <= u64::from(depth) {
            proof! { syntax::closed_single_identity(dag::unfold(_before@,e as nat),dag::unfold(_before@,value as nat),depth as nat); }
            return Some(e);
        }
        if let Some(r)=store.cached_subst(e,value,depth) { return Some(r); }
        let node=store.shape(e);
        proof! { source_expansion(_before@,e,node); }
        let rebuilt=match node {
            Shape::Bound(i) => {
                let (replace,index)=indices::substitution_index(i,depth,1);
                if replace {
                    let result=shift(store,value,0,depth);
                    proof! {
                        reveal_with_fuel(syntax::substitute_at,2);
                        reveal_with_fuel(dag::unfold,2);
                    }
                    return result;
                }
                Shape::Bound(index)
            },
            Shape::Rigid(_) => { return Some(e); },
            Shape::App(a,b) => {
                let x=subst(store,a,value,depth)?;
                let _middle = snapshot!(store.nodes());
                proof! { dag::unfold_prefix(_before@,_middle@,_before@.len(),value as nat); }
                let y=subst(store,b,value,depth)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::App(x,y)
            },
            Shape::Bind(k,a,b) => {
                let next=depth.checked_add(1)?;
                let x=subst(store,a,value,depth)?;
                let _middle = snapshot!(store.nodes());
                proof! { dag::unfold_prefix(_before@,_middle@,_before@.len(),value as nat); }
                let y=subst(store,b,value,next)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::Bind(k,x,y)
            },
            Shape::Let(a,v,b) => {
                let next=depth.checked_add(1)?;
                let x=subst(store,a,value,depth)?;
                let _first = snapshot!(store.nodes());
                proof! { dag::unfold_prefix(_before@,_first@,_before@.len(),value as nat); }
                let z=subst(store,v,value,depth)?;
                let _second = snapshot!(store.nodes());
                proof! { dag::unfold_prefix(_before@,_second@,_before@.len(),value as nat); }
                let y=subst(store,b,value,next)?;
                proof! {
                    extension_transitive(_before@,_first@,_second@);
                    extension_transitive(_first@,_second@,store.nodes());
                    extension_transitive(_before@,_second@,store.nodes());
                    dag::unfold_prefix(_before@,_first@,_before@.len(),v as nat);
                    dag::unfold_prefix(_before@,_second@,_before@.len(),b as nat);
                    dag::unfold_prefix(_first@,store.nodes(),_first@.len(),x as nat);
                    dag::unfold_prefix(_second@,store.nodes(),_second@.len(),z as nat);
                }
                Shape::Let(x,z,y)
            },
            Shape::Proj(n,i,a) => {
                let x=subst(store,a,value,depth)?;
                Shape::Proj(n,i,x)
            },
        };
        let _after = snapshot!(store.nodes());
        proof! {
            reveal_with_fuel(syntax::substitute_at,2);
            assert(expansion(rebuilt,_after@)==syntax::substitute_at(
                dag::unfold(_before@,e as nat),dag::unfold(_before@,value as nat),depth as nat));
        }
        let r=store.intern(rebuilt)?;
        proof! {
            extension_transitive(_before@,_after@,store.nodes());
            dag::unfold_prefix(_before@,store.nodes(),_before@.len(),e as nat);
            dag::unfold_prefix(_before@,store.nodes(),_before@.len(),value as nat);
        }
        store.save_subst(e,value,depth,r);
        Some(r)
    }
}

verified_generic_fn! {
#[cfg_attr(verus,verifier::rlimit(20))]
    pub(crate) fn block<S:Store>(store:&mut S,e:u32,depth:u32) -> (result:Option<u32>)
[requires valid(store), e < store.nodes().len(),
        ensures valid(final(store)), final(store).payloads()==old(store).payloads(), final(store).arguments()==old(store).arguments(),
            dag::agrees(old(store).nodes(),final(store).nodes(),old(store).nodes().len()),
            match result {
                None => true,
                Some(r) => r < final(store).nodes().len() &&
                    dag::unfold(final(store).nodes(),r as nat)==syntax::substitute_block(
                        dag::unfold(old(store).nodes(),e as nat),arguments_meaning(old(store).nodes(),old(store).arguments()),depth as nat),
            },
        decreases e,]
{
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("scope", e);
        let _before = snapshot!(store.nodes());
        let _arguments = snapshot!(store.arguments());
        if store.bound(e) <= u64::from(depth) {
            proof! { syntax::closed_block_identity(dag::unfold(_before@,e as nat),arguments_meaning(_before@,_arguments@),depth as nat); }
            return Some(e);
        }
        if let Some(r)=store.cached_block(e,depth) { return Some(r); }
        let node=store.shape(e);
        proof! { source_expansion(_before@,e,node); }
        let rebuilt=match node {
            Shape::Bound(i) => {
                let count=store.argument_count();
                if count > u32::MAX as usize { return None; }
                let (replace,index)=indices::substitution_index(i,depth,count as u32);
                if replace {
                    let value=store.argument(index as usize);
                    proof! { assert(value == store.arguments()[index as int]); }
                    let result=shift(store,value,0,depth);
                    proof! {
                        reveal_with_fuel(syntax::substitute_block,2);
                        reveal_with_fuel(dag::unfold,2);
                    }
                    return result;
                }
                Shape::Bound(index)
            },
            Shape::Rigid(_) => { return Some(e); },
            Shape::App(a,b) => {
                let x=block(store,a,depth)?;
                let _middle = snapshot!(store.nodes());
                proof! { arguments_stable(_before@,_middle@,_arguments@); }
                let y=block(store,b,depth)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::App(x,y)
            },
            Shape::Bind(k,a,b) => {
                let next=depth.checked_add(1)?;
                let x=block(store,a,depth)?;
                let _middle = snapshot!(store.nodes());
                proof! { arguments_stable(_before@,_middle@,_arguments@); }
                let y=block(store,b,next)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::Bind(k,x,y)
            },
            Shape::Let(a,v,b) => {
                let next=depth.checked_add(1)?;
                let x=block(store,a,depth)?;
                let _first = snapshot!(store.nodes());
                proof! { arguments_stable(_before@,_first@,_arguments@); }
                let z=block(store,v,depth)?;
                let _second = snapshot!(store.nodes());
                proof! { arguments_stable(_before@,_second@,_arguments@); }
                let y=block(store,b,next)?;
                proof! {
                    extension_transitive(_before@,_first@,_second@);
                    extension_transitive(_first@,_second@,store.nodes());
                    extension_transitive(_before@,_second@,store.nodes());
                    dag::unfold_prefix(_before@,_first@,_before@.len(),v as nat);
                    dag::unfold_prefix(_before@,_second@,_before@.len(),b as nat);
                    dag::unfold_prefix(_first@,store.nodes(),_first@.len(),x as nat);
                    dag::unfold_prefix(_second@,store.nodes(),_second@.len(),z as nat);
                }
                Shape::Let(x,z,y)
            },
            Shape::Proj(n,i,a) => {
                let x=block(store,a,depth)?;
                Shape::Proj(n,i,x)
            },
        };
        let _after = snapshot!(store.nodes());
        proof! {
            reveal_with_fuel(syntax::substitute_block,2);
            assert(expansion(rebuilt,_after@)==syntax::substitute_block(
                dag::unfold(_before@,e as nat),arguments_meaning(_before@,_arguments@),depth as nat));
        }
        let r=store.intern(rebuilt)?;
        proof! {
            extension_transitive(_before@,_after@,store.nodes());
            dag::unfold_prefix(_before@,store.nodes(),_before@.len(),e as nat);
            arguments_stable(_before@,store.nodes(),_arguments@);
        }
        store.save_block(e,depth,r);
        Some(r)
    }
}

verified_generic_fn! {
#[cfg_attr(verus,verifier::rlimit(20))]
    pub(crate) fn close_atom<S:Store>(store:&mut S,e:u32,target:u32,depth:u32) -> (result:Option<u32>)
[requires valid(store), e < store.nodes().len(),
        ensures valid(final(store)), final(store).payloads()==old(store).payloads(), final(store).arguments()==old(store).arguments(),
            dag::agrees(old(store).nodes(),final(store).nodes(),old(store).nodes().len()),
            match result {
                None => true,
                Some(r) => r < final(store).nodes().len() &&
                    dag::unfold(final(store).nodes(),r as nat)==crate::abstraction::abstract_atom(
                        dag::unfold(old(store).nodes(),e as nat),target,depth as nat),
            },
        decreases e,]
{
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("scope", e);
        let _before = snapshot!(store.nodes());
        if !store.may_contain_atom(e,target) {
            proof! {crate::abstraction::absent_unchanged(dag::unfold(_before@,e as nat),target,depth as nat);}
            return Some(e);
        }
        if let Some(r)=store.cached_abstract(e,target,depth) { return Some(r); }
        let node=store.shape(e);
        proof! { source_expansion(_before@,e,node); }
        let rebuilt=match node {
            Shape::Bound(_) => { return Some(e); },
            Shape::Rigid(token) => {
                if token!=target { return Some(e); }
                Shape::Bound(depth)
            },
            Shape::App(a,b) => {
                let x=close_atom(store,a,target,depth)?;
                let _middle = snapshot!(store.nodes());
                let y=close_atom(store,b,target,depth)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::App(x,y)
            },
            Shape::Bind(k,a,b) => {
                let next=depth.checked_add(1)?;
                let x=close_atom(store,a,target,depth)?;
                let _middle = snapshot!(store.nodes());
                let y=close_atom(store,b,target,next)?;
                proof! {
                    extension_transitive(_before@,_middle@,store.nodes());
                    dag::unfold_prefix(_before@,_middle@,_before@.len(),b as nat);
                    dag::unfold_prefix(_middle@,store.nodes(),_middle@.len(),x as nat);
                }
                Shape::Bind(k,x,y)
            },
            Shape::Let(a,v,b) => {
                let next=depth.checked_add(1)?;
                let x=close_atom(store,a,target,depth)?;
                let _first = snapshot!(store.nodes());
                let z=close_atom(store,v,target,depth)?;
                let _second = snapshot!(store.nodes());
                let y=close_atom(store,b,target,next)?;
                proof! {
                    extension_transitive(_before@,_first@,_second@);
                    extension_transitive(_first@,_second@,store.nodes());
                    extension_transitive(_before@,_second@,store.nodes());
                    dag::unfold_prefix(_before@,_first@,_before@.len(),v as nat);
                    dag::unfold_prefix(_before@,_second@,_before@.len(),b as nat);
                    dag::unfold_prefix(_first@,store.nodes(),_first@.len(),x as nat);
                    dag::unfold_prefix(_second@,store.nodes(),_second@.len(),z as nat);
                }
                Shape::Let(x,z,y)
            },
            Shape::Proj(n,i,a) => {
                let x=close_atom(store,a,target,depth)?;
                Shape::Proj(n,i,x)
            },
        };
        let _after = snapshot!(store.nodes());
        proof! {
            reveal_with_fuel(crate::abstraction::abstract_atom,2);
            assert(expansion(rebuilt,_after@)==crate::abstraction::abstract_atom(dag::unfold(_before@,e as nat),target,depth as nat));
        }
        let r=store.intern(rebuilt)?;
        proof! {
            extension_transitive(_before@,_after@,store.nodes());
            dag::unfold_prefix(_before@,store.nodes(),_before@.len(),e as nat);
        }
        store.save_abstract(e,target,depth,r);
        Some(r)
    }
}
