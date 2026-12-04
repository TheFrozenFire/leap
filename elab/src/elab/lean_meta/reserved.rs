//! Re-entry for the declarations Lean realizes on demand (reserved names and unfolding equations): the native
//! elaborator holds the recursion metadata of the build's own modules, which Lean's extension states lack.
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::name::Name;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use lean_rt::typed::Erased;
use lean_rt::prims::sys::io_ok;

impl<C: Core> crate::elab::Elab<C> {
    /// Pass a live module's equation query to the same registry Lean code uses.
    pub(in crate::elab) fn registered_eqns(&mut self, name: Name) -> Option<crate::meta::R<Option<Vec<Name>>>> {
        let reference = self.get_ref().clone();
        let mut meta = super::Meta::enter(self).filter(|_| super::file_build())?;
        let rt = &mut meta.rt;
        let result = super::messages::run_frame(rt, &reference, crate::meta::Ctx(0), &[], |rt, spec| {
            let name = super::syntax::lean_name_owned(&mut rt.host, name);
            lean_rt::calls::query_eqns(rt, spec, name, lean_rt::typed::Erased)
        }).map(|out| out.borrow().get().map(|names| names.iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect()));
        drop(meta);
        Some(result)
    }
}

/// `f` in the caller's Core context and state, the constants it adds published to Lean's environment.
pub(super) fn realize<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: Ref<'_, lean_rt::views::CoreContext>, csref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, f: impl FnOnce(&mut crate::elab::Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    // `realizeConst` reports the realization's messages at the caller's reference (`setAllDiagRanges` at `getRef`).
    let reference = lean_rt::calls::core_reference(rt, ctx)?;
    let reference = super::syntax::of_lean(&mut rt.host, reference.borrow().erase())?;
    // Marked in the caller's environment, after what it went back from left (`with_core`).
    let mut marks = (0, 0, 0);
    let r = super::options::with_core(rt, ctx, csref, |e| {
        marks = (e.effects.consts.len(), e.aux_decls.len(), e.replayed.len());
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        let saved_reference = reference.head_pos().map(|_| e.replace_ref(reference.clone()));
        e.m.set_lctx(crate::meta::Ctx(0));
        e.m.set_transparency(crate::meta::Transparency::Default);
        e.m.enter_depth();
        let r = f(e);
        e.m.exit_depth();
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        if let Some(outer) = saved_reference { e.replace_ref(outer); }
        r
    })?;
    let (consts, aux, replayed) = marks;
    let added: Vec<Name> = {
        let e = rt.elab();
        let mut added: Vec<Name> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        added
    };
    super::env::added_constants(rt, &added, csref.raw());
    // What the realizations found made already, in the caller's environment too (`realizeConst`'s replay).
    let replays: Vec<Name> = { let e = rt.elab(); let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
    super::env::replayed_constants(rt, &replays, csref.raw());
    Ok(r)
}

/// `Option Name` as a Lean object.
fn some_name<C: Core>(rt: &mut Rt<MetaHost<C>>, n: Option<Name>) -> O {
    match n {
        Some(n) => {
            let name = lean_name(&mut rt.host, n);
            inc(name);
            unsafe {
                let some = alloc_ctor(1, 1, 0);
                ctor_set(some, 0, name);
                some
            }
        }
        None => bx(0),
    }
}

// `executeReservedNameAction (name)` and the Core context, state reference and world: the native realization of a
// name the native elaborator reserves, Lean's registered actions for any other. A realization a branch the caller's
// environment left made is replayed into it, as `realizeConst` replays its memo.
fn execute_reserved_name_action_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[0] as O);
    let (cctx, csref) = (super::boundary::lent_core_context(a[1] as O), super::boundary::lent_cell(a[2] as O));
    let core_env = super::boundary::state_env(csref);
    if let Some(made) = rt.elab().realization_of(name) && super::env::hidden(rt, core_env, name) {
        super::layers::prepare_caller(rt, a[2] as O)?;
        super::env::replayed_constants(rt, &made, a[2] as O);
        publish_congr_kinds(rt, a[2] as O, name)?;
        return Ok(io_ok(bx(0)) as u64);
    }
    let native = {
        let e = rt.elab();
        e.m.find(name).is_none() && e.reserved_name(name).is_some()
    };
    let parent = rt.elab().m.st_ref().names.prefix(name);
    if !native || super::env::hidden(rt, core_env, parent) {
        return rt.fallback(a);
    }
    match realize(rt, cctx, csref, |e| e.realize_reserved(name))? {
        Ok(()) => {
            publish_congr_kinds(rt, a[2] as O, name)?;
            Ok(io_ok(bx(0)) as u64)
        }
        Err(x) => super::boundary::ex_error(rt, x),
    }
}

/// Lean code that asks for a congruence theorem (`mkCongrSimpForConst?`, `mkHCongrWithArityForConst?`) reads its
/// argument kinds from `congrKindsExt` next: the reserved-name action's `modifyEnv` in the caller's environment, for a
/// theorem realized now or replayed.
fn publish_congr_kinds<C: Core>(rt: &mut Rt<MetaHost<C>>, state: O, name: Name) -> R<()> {
    // `congrKindsExt` holds exactly the congruence theorems' kinds: a name it has no entry for needs none published.
    let Some(kinds) = rt.elab().m.info().congr_kinds.get(&name).cloned() else { return Ok(()) };
    super::env::publish_congr_kinds(rt, state, name, &kinds)
}

/// Dispatch a native unfolding query in the calling environment, including the
/// declarations that the pointwise and constant equations realize on this branch.
fn unfold_query<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: &[u64],
    core_arg: usize,
    query: impl FnOnce(&mut crate::elab::Elab<C>, Name) -> crate::meta::R<Option<Name>>,
) -> R<u64> {
    let name = native_name(&mut rt.host, a[0] as O);
    let (cctx, csref) = (super::boundary::lent_core_context(a[core_arg] as O), super::boundary::lent_cell(a[core_arg + 1] as O));
    let core_env = super::boundary::state_env(csref);
    if rt.elab().m.find(name).is_none() || super::env::hidden(rt, core_env, name) {
        return rt.fallback(a);
    }
    match realize(rt, cctx, csref, |e| query(e, name))? {
        Ok(r) => Ok(io_ok(some_name(rt, r)) as u64),
        Err(x) => super::boundary::ex_error(rt, x),
    }
}

fn get_unfold_eqn_for_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let non_rec = a[1] & 1 != 0;
    unfold_query(rt, a, 4, |e, n| e.unfold_eqn_for(n, non_rec))
}

fn get_const_unfold_eqn_for_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    unfold_query(rt, a, 3, |e, n| e.const_unfold_eqn_for(n))
}

fn generate_eqns_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    if !super::file_build() {
        return rt.fallback(a);
    }
    let name = native_name(&mut rt.host, a[0] as O);
    let (cctx, csref) = (super::boundary::lent_core_context(a[3] as O), super::boundary::lent_cell(a[4] as O));
    let env = super::boundary::state_env(csref);
    if !super::env::engine_environment(env) || super::env::hidden(rt, env, name) {
        return rt.fallback(a);
    }
    match realize(rt, cctx, csref, |e| e.generate_eqns(name))? {
        Ok(Some(names)) => {
            let names: Vec<_> = names.into_iter().map(|name| lean_name(&mut rt.host, name)).collect();
            let names = lean_rt::prims::array::mk_array(&names);
            Ok(io_ok(super::env::some(names)) as u64)
        }
        Ok(None) => Ok(io_ok(bx(0)) as u64),
        Err(e) => super::boundary::ex_error(rt, e),
    }
}

/// `getEqnsFor? (declName)` in `MetaM`: the engine's `eqns_for`, which registers what it finds as the equation
/// theorems `isEqnThm?` reads, for Lean callers as for native ones.
fn get_eqns_for_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    if !super::file_build() {
        return rt.fallback(a);
    }
    let name = native_name(&mut rt.host, a[0] as O);
    let (cctx, csref) = (super::boundary::lent_core_context(a[3] as O), super::boundary::lent_cell(a[4] as O));
    let env = super::boundary::state_env(csref);
    if !super::env::engine_environment(env) || super::env::hidden(rt, env, name) {
        return rt.fallback(a);
    }
    match realize(rt, cctx, csref, |e| e.eqns_for(name))? {
        Ok(Some(names)) => {
            let names: Vec<_> = names.into_iter().map(|name| lean_name(&mut rt.host, name)).collect();
            let names = lean_rt::prims::array::mk_array(&names);
            Ok(io_ok(super::env::some(names)) as u64)
        }
        Ok(None) => Ok(io_ok(bx(0)) as u64),
        Err(e) => super::boundary::ex_error(rt, e),
    }
}

/// `isEqnThm? (thmName)` (`opt`) or `isEqnThm (thmName)` with the Core state reference `a[cs]`: the definition whose
/// registered equation theorem `thmName` is (`eqnsExt`'s `mapInv`, the engine's registry), in an environment the
/// engine's `getEqnsFor?` serves; Lean's own reading otherwise.
fn is_eqn_thm_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64], cs: usize, opt: bool) -> R<u64> {
    let env = super::boundary::state_env(super::boundary::lent_cell(a[cs] as O));
    if !super::file_build() || !super::env::engine_environment(env) {
        return rt.fallback(a);
    }
    let thm = native_name(&mut rt.host, a[0] as O);
    let owner = rt.elab().is_eqn_thm(thm);
    let r = if opt { owner.map_or(bx(0), |n| super::env::some(lean_name(&mut rt.host, n))) } else { bx(usize::from(owner.is_some())) };
    Ok(io_ok(r) as u64)
}

lean_rt::prim! {
    fn get_eqns_for[C: Core](rt: MetaHost<C>, name: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(get_eqns_for_in(rt, &[name.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `isEqnThm? (thmName : @&)` in `CoreM`.
    fn is_eqn_thm_opt[C: Core](rt: MetaHost<C>, thm: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(is_eqn_thm_in(rt, &[thm.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], 2, true))
    }
}

lean_rt::prim! {
    /// `isEqnThm?._redArg (thmName : @&) (csref : @&)`.
    fn is_eqn_thm_opt_red[C: Core](rt: MetaHost<C>, thm: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(is_eqn_thm_in(rt, &[thm.raw() as u64, csref.raw() as u64, bx(0) as u64], 1, true))
    }
}

lean_rt::prim! {
    /// `isEqnThm (thmName : @&)` in `CoreM`.
    fn is_eqn_thm_bool[C: Core](rt: MetaHost<C>, thm: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(is_eqn_thm_in(rt, &[thm.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], 2, false))
    }
}

lean_rt::prim! {
    /// `isEqnThm._redArg (thmName : @&) (csref : @&)`.
    fn is_eqn_thm_bool_red[C: Core](rt: MetaHost<C>, thm: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(is_eqn_thm_in(rt, &[thm.raw() as u64, csref.raw() as u64, bx(0) as u64], 1, false))
    }
}

// `isReservedName (env) (name)`: a name the native elaborator reserves, or one Lean's registered predicates reserve.
fn is_reserved_name_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[1] as O);
    let parent = rt.elab().m.st_ref().names.prefix(name);
    if rt.elab().reserved_name(name).is_some() && !super::env::hidden(rt, a[0] as O, parent) {
        return Ok(1);
    }
    rt.fallback(a)
}

lean_rt::prim! {
    /// `isReservedName (env) (name)`.
    fn is_reserved_name[C: Core](rt: MetaHost<C>, env: Obj, name: Obj) -> u8 {
        is_reserved_name_in(rt, &[env.borrow().raw() as u64, name.borrow().raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `executeReservedNameAction (name)` in `CoreM`.
    fn execute_reserved_name_action[C: Core](rt: MetaHost<C>, name: Obj, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(execute_reserved_name_action_in(rt, &[name.borrow().raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `getUnfoldEqnFor? (declName) (nonRec)` in `MetaM`.
    fn get_unfold_eqn_for[C: Core](rt: MetaHost<C>, name: Obj, non_rec: u8, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(get_unfold_eqn_for_in(rt, &[name.borrow().raw() as u64, non_rec as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `getConstUnfoldEqnFor? (declName)` in `MetaM`.
    fn get_const_unfold_eqn_for[C: Core](rt: MetaHost<C>, name: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(get_const_unfold_eqn_for_in(rt, &[name.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// The default `GetEqnsFn`, reached after more recently registered getters.
    fn generate_eqns[C: Core](rt: MetaHost<C>, name: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(generate_eqns_in(rt, &[name.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("Lean.isReservedName", is_reserved_name::<C>());
    rt.over_typed("Lean.executeReservedNameAction", execute_reserved_name_action::<C>());
    rt.over_typed("Lean.Meta.getConstUnfoldEqnFor?", get_const_unfold_eqn_for::<C>());
    rt.over_typed("Lean.Meta.getUnfoldEqnFor?", get_unfold_eqn_for::<C>());
    rt.over_typed("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.getEqnsFor?", generate_eqns::<C>());
    rt.over_typed("Lean.Meta.getEqnsFor?", get_eqns_for::<C>());
    rt.over_typed("Lean.Meta.isEqnThm?", is_eqn_thm_opt::<C>());
    rt.over_typed("Lean.Meta.isEqnThm?._redArg", is_eqn_thm_opt_red::<C>());
    rt.over_typed("Lean.Meta.isEqnThm", is_eqn_thm_bool::<C>());
    rt.over_typed("Lean.Meta.isEqnThm._redArg", is_eqn_thm_bool_red::<C>());
}
