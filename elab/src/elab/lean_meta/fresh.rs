//! Fresh compiler names and core identifiers, using Lean's state references and Nat counters.
use super::{MetaHost, Rt};
use crate::core::Core;
use lean_rt::{
    interp::R,
    obj::{Any, Obj, Ref},
    typed::Erased,
    view::{IoResult, Nat, StRef},
    views::{self as lean, NameView},
};

const CORE_ID: &str = "Lean.mkFreshId._at_.Lean.mkFreshFVarId._at_._private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.mkNewFVarId.spec_0.spec_0";
const FVAR_ID: &str = "Lean.mkFreshFVarId._at_._private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.mkNewFVarId.spec_0";
const REFRESH: &str =
    "_private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.refreshBinderName";

fn successor(n: Ref<Nat>) -> Obj<Nat> {
    match n.small() {
        Some(i) if i < usize::MAX >> 1 => Obj::small(i + 1),
        _ => Obj::of_big(n.big() + 1u8),
    }
}

fn core_id_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    reference: Ref<StRef<lean::CoreState>>,
) -> R<Obj<IoResult<lean::Name>>> {
    let name = reference.modify(rt, |state| {
        let mut state = state.into_mut();
        let mut generator = state.take_ngen().into_mut();
        let name = Obj::<lean::Name>::num(
            generator.get().name_prefix().to_owned(),
            generator.get().idx().to_owned(),
        );
        generator.set_idx(successor(generator.get().idx()));
        state.set_ngen(generator.into_obj());
        (state.into_obj(), name)
    })?;
    Ok(Obj::<IoResult<lean::Name>>::ok(name))
}

fn binder_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    prefix: Obj<lean::Name>,
    reference: Ref<StRef<lean::CompilerMState>>,
) -> R<Obj<IoResult<lean::Name>>> {
    let name = reference.modify(rt, |state| {
        let mut state = state.into_mut();
        let name = Obj::<lean::Name>::num(prefix, state.get().next_idx().to_owned());
        state.set_next_idx(successor(state.get().next_idx()));
        (state.into_obj(), name)
    })?;
    Ok(Obj::<IoResult<lean::Name>>::ok(name))
}

fn refresh_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    name: Obj<lean::Name>,
    unique_idents: u8,
    reference: Ref<StRef<lean::CompilerMState>>,
) -> R<Obj<IoResult<lean::Name>>> {
    match name.borrow().view() {
        NameView::Num(n) => binder_in(rt, n.pre().to_owned(), reference),
        _ if unique_idents != 0 => binder_in(rt, name, reference),
        _ => Ok(Obj::<IoResult<lean::Name>>::ok(name)),
    }
}

lean_rt::prim! {
    fn core_id[C: Core](rt: MetaHost<C>, _a: usize, _b: Ref<Any>,
        _c: Ref<Any>, _d: Ref<Any>, _e: Ref<Any>,
        state: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        core_id_in(rt, state)
    }
}

lean_rt::prim! {
    fn core_id_reduced[C: Core](rt: MetaHost<C>, state: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        core_id_in(rt, state)
    }
}

lean_rt::prim! {
    fn fresh_binder[C: Core](rt: MetaHost<C>, prefix: Obj<lean::Name>, _ctx: Ref<Any>,
        state: Ref<StRef<lean::CompilerMState>>, _core_ctx: Ref<Any>,
        _core_state: Ref<Any>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        binder_in(rt, prefix, state)
    }
}

lean_rt::prim! {
    fn fresh_binder_reduced[C: Core](rt: MetaHost<C>, prefix: Obj<lean::Name>,
        state: Ref<StRef<lean::CompilerMState>>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        binder_in(rt, prefix, state)
    }
}

lean_rt::prim! {
    fn refresh_binder[C: Core](rt: MetaHost<C>, _ctx: usize, name: Obj<lean::Name>,
        unique_idents: u8, _subst: Ref<Any>, _compiler_ctx: Ref<Any>,
        state: Ref<StRef<lean::CompilerMState>>, _core_ctx: Ref<Any>,
        _core_state: Ref<Any>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        refresh_in(rt, name, unique_idents, state)
    }
}

lean_rt::prim! {
    fn refresh_binder_reduced[C: Core](rt: MetaHost<C>, name: Obj<lean::Name>, unique_idents: u8,
        state: Ref<StRef<lean::CompilerMState>>, _w: Erased) -> Obj<IoResult<lean::Name>> {
        refresh_in(rt, name, unique_idents, state)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed(FVAR_ID, core_id::<C>());
    rt.over_typed(CORE_ID, core_id::<C>());
    rt.over_typed(&format!("{CORE_ID}._redArg"), core_id_reduced::<C>());
    rt.over_typed("Lean.Compiler.LCNF.mkFreshBinderName", fresh_binder::<C>());
    rt.over_typed(
        "Lean.Compiler.LCNF.mkFreshBinderName._redArg",
        fresh_binder_reduced::<C>(),
    );
    rt.over_typed(REFRESH, refresh_binder::<C>());
    rt.over_typed(&format!("{REFRESH}._redArg"), refresh_binder_reduced::<C>());
}

#[cfg(test)]
mod tests;
