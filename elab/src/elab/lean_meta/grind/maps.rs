//! Grind's persistent origin maps. Origin equality and hashing use its name, across all four constructors.
use super::*;
use super::super::phm::{self, Keys};
use lean_rt::view::{Array, Bool, List, Opt, Prod};
use lean_rt::views::{GrindEMatchTheorem, GrindOrigin, GrindOriginView, GrindTheorems, HeadIndexView, Name, PhmNode};
use std::convert::Infallible;

type Theorem = GrindEMatchTheorem;
type State = GrindTheorems<Theorem>;
type States = Array<State>;
type TheoremList = List<Theorem>;
type Retrieved = Opt<Prod<TheoremList, States>>;

const INSERT: [&str; 2] = [
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.ExtensionState.addEntry.spec_0.spec_1.spec_2._redArg",
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.TheoremsArray.insert._at_._private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremPatterns.spec_0.spec_0.spec_2.spec_5._redArg",
];

const THEOREMS_INSERT: [&str; 2] = [
    "Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.ExtensionState.addEntry.spec_0",
    "Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.TheoremsArray.insert._at_._private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremPatterns.spec_0.spec_0",
];

struct Origins;
impl Origins {
    fn name(key: Ref<GrindOrigin>) -> Ref<Name> {
        match key.view() {
            GrindOriginView::Decl(v) => v.decl_name(),
            GrindOriginView::Fvar(v) => v.fvar_id(),
            GrindOriginView::Stx(v) => v.id(),
            GrindOriginView::Local(v) => v.id(),
        }
    }
}
impl Keys<GrindOrigin> for Origins {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<GrindOrigin>) -> Result<u64, Self::Error> { Ok(Self::name(key).hash()) }
    fn equal(&mut self, key: Ref<GrindOrigin>, other: Ref<GrindOrigin>) -> Result<bool, Self::Error> {
        Ok(Self::name(key).eq(Self::name(other)))
    }
}

lean_rt::prim! {
    fn insert[C: Core](rt: H<C>, node: Obj<PhmNode<GrindOrigin, Any>>, hash: usize, depth: usize, key: Obj<GrindOrigin>, value: Obj) -> Obj<PhmNode<GrindOrigin, Any>> {
        Ok(phm::phm_insert(&mut Origins, node, hash as u64, depth as u64, key, value).unwrap())
    }
}

struct Names;
impl Keys<Name> for Names {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<Name>) -> Result<u64, Self::Error> { Ok(key.hash()) }
    fn equal(&mut self, key: Ref<Name>, other: Ref<Name>) -> Result<bool, Self::Error> { Ok(key.eq(other)) }
}

lean_rt::prim! {
    /// `Theorems.insert` for Lean's E-matching theorem instance: consume its first symbol, restore its
    /// origin, and prepend it to both indexes. Map shapes and list order follow the persistent-map API.
    fn theorem_insert[C: Core](rt: H<C>, state: Obj<State>, theorem: Obj<Theorem>) -> Obj<State> {
        theorem_insert_in(rt, state, theorem)
    }
}

fn theorem_insert_in<C: Core>(rt: &mut Rt<H<C>>, state: Obj<State>, theorem: Obj<Theorem>) -> R<Obj<State>> {
    let Some((symbol, tail)) = theorem.borrow().symbols().uncons() else { return rt.fallback_fn((state, theorem)); };
    let HeadIndexView::Const(v) = symbol.view() else { return rt.fallback_fn((state, theorem)); };
    let name = v.const_name().to_owned();
    let tail = tail.to_owned();
    let mut theorem = theorem.into_mut();
    theorem.set_symbols(tail);
    let theorem = theorem.into_obj();
    let origin = theorem.borrow().origin().to_owned();
    let hash = name.borrow().hash();
    let origin_hash = Origins.hash(origin.borrow()).unwrap();
    let old = phm::phm_find(state.borrow().smap(), hash, |k| Names.equal(name.borrow(), k)).unwrap()
        .map_or_else(|| Obj::<TheoremList>::list_of(std::iter::empty()), |(_, v)| v.to_owned());
    let old_origin = phm::phm_find(state.borrow().omap(), origin_hash, |k| Origins.equal(origin.borrow(), k)).unwrap()
        .map_or_else(|| Obj::<TheoremList>::list_of(std::iter::empty()), |(_, v)| v.to_owned());
    let mut state = state.into_mut();
    let origins = phm::phm_insert(&mut Origins, state.take_origins(), origin_hash, 1, origin.clone(), Obj::scalar(0)).unwrap();
    state.set_origins(origins);
    let erased = phm::phm_erase(&mut Origins, state.take_erased(), origin_hash, origin.borrow()).unwrap();
    state.set_erased(erased);
    let smap = phm::phm_insert(&mut Names, state.take_smap(), hash, 1, name, Obj::<TheoremList>::cons(theorem.clone(), old)).unwrap();
    state.set_smap(smap);
    let omap = phm::phm_insert(&mut Origins, state.take_omap(), origin_hash, 1, origin, Obj::<TheoremList>::cons(theorem, old_origin)).unwrap();
    state.set_omap(omap);
    Ok(state.into_obj())
}

/// Imported theorem arrays are scanned in import order, including later entries shadowed by a
/// partially activated theorem reinserted into the first element.
fn retrieve_in(states: Ref<States>, name: Ref<Name>) -> Obj<Retrieved> {
    let hash = name.hash();
    let mut result = Vec::new();
    let mut updated = states.to_owned();
    for (i, state) in states.iter().enumerate() {
        let smap = state.smap();
        if let Some((_, list)) = phm::phm_find(smap, hash, |key| Names.equal(name, key)).unwrap() {
            result.extend(list.iter().map(Ref::to_owned));
            let smap = phm::phm_erase(&mut Names, smap.to_owned(), hash, name).unwrap();
            let mut state = state.to_owned().into_mut();
            state.set_smap(smap);
            updated.put(i, state.into_obj());
        }
    }
    if result.is_empty() { return Obj::none(); }
    Obj::some(Obj::pair(Obj::list_of(result.into_iter()), updated))
}

fn is_erased_in(states: Ref<States>, origin: Ref<GrindOrigin>) -> bool {
    let hash = Origins.hash(origin).unwrap();
    states.iter().any(|state| phm::phm_find(state.erased(), hash, |key| Origins.equal(origin, key)).unwrap().is_some())
}

lean_rt::prim! {
    fn retrieve[C: Core](rt: H<C>, _ty: Erased, states: Obj<States>, name: Obj<Name>) -> Obj<Retrieved> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn retrieve_reduced[C: Core](rt: H<C>, states: Obj<States>, name: Obj<Name>) -> Obj<Retrieved> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn is_erased[C: Core](rt: H<C>, _ty: Erased, states: Ref<States>, origin: Ref<GrindOrigin>) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_reduced[C: Core](rt: H<C>, states: Ref<States>, origin: Ref<GrindOrigin>) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_boxed[C: Core](rt: H<C>, _ty: Obj, states: Obj<States>, origin: Obj<GrindOrigin>) -> Obj<Bool> {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())))
    }
}

lean_rt::prim! {
    fn is_erased_boxed_reduced[C: Core](rt: H<C>, states: Obj<States>, origin: Obj<GrindOrigin>) -> Obj<Bool> {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for name in INSERT { rt.over_typed(name, insert::<C>()); }
    for name in THEOREMS_INSERT { rt.over_typed(name, theorem_insert::<C>()); }
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.retrieve?", retrieve::<C>());
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.retrieve?._redArg", retrieve_reduced::<C>());
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.isErased", is_erased::<C>());
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.isErased._redArg", is_erased_reduced::<C>());
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.isErased._boxed", is_erased_boxed::<C>());
    rt.over_typed("Lean.Meta.Grind.TheoremsArray.isErased._redArg._boxed", is_erased_boxed_reduced::<C>());
}

#[cfg(test)]
mod tests;
