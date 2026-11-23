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
        let query = super::fun(rt, "Leap.queryEqns");
        let result = super::messages::run_frame(rt, &reference, crate::meta::Ctx(0), &[], |rt, spec| {
            let name = lean_name(&mut rt.host, name);
            rt.call_borrowing(query, &[spec as u64, name as u64, bx(0) as u64])
        }).map(|out| {
            if is_scalar(out.0) { return None; }
            let names = unsafe { ctor_get(out.0, 0) };
            Some((0..unsafe { array_size(names) }).map(|i| {
                native_name(&mut rt.host, unsafe { array_get(names, i) })
            }).collect())
        }).map_err(|lean_rt::interp::Trap(t)| crate::meta::Ex::error(t));
        drop(meta);
        Some(result)
    }
}

/// `f` in the caller's Core context and state, the constants it adds published to Lean's environment.
pub(super) fn realize<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: O, state: O, f: impl FnOnce(&mut crate::elab::Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    let (consts, aux, replayed) = {
        let e = rt.elab();
        (e.effects.consts.len(), e.aux_decls.len(), e.replayed.len())
    };
    let r = super::options::with_core(rt, ctx, state, |e| {
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        e.m.set_lctx(crate::meta::Ctx(0));
        e.m.set_transparency(crate::meta::Transparency::Default);
        e.m.enter_depth();
        let r = f(e);
        e.m.exit_depth();
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        r
    })?;
    let added: Vec<Name> = {
        let e = rt.elab();
        let mut added: Vec<Name> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        added
    };
    super::env::added_constants(rt, &added, state);
    // What the realizations found made already, in the caller's environment too (`realizeConst`'s replay).
    let replays: Vec<Name> = { let e = rt.elab(); let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
    super::env::replayed_constants(rt, &replays, state);
    if super::file_build() && !added.is_empty() {
        use crate::record::{Record, Tag};
        let realized_tag = |record: &Record| {
            matches!(*record, Record::Tag(Tag::Defeq | Tag::BackwardDefeq, name) if added.contains(&name))
        };
        let (mut strict, mut backward) = (Vec::new(), Vec::new());
        // Move only these declarations' pending tags into the frame where they were realized.
        for record in rt.elab().new_entries.iter().filter(|record| realized_tag(record)) {
            if let Record::Tag(tag, name) = *record {
                if tag == Tag::Defeq { strict.push(name); } else { backward.push(name); }
            }
        }
        super::env::publish_equation_tags(rt, state, &strict, &backward)?;
        rt.elab().new_entries.retain(|record| !realized_tag(record));
    }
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
// name the native elaborator reserves, Lean's registered actions for any other.
fn execute_reserved_name_action_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[0] as O);
    let core_env = unsafe { ctor_get(*cell_val(a[2] as O), 0) };
    let (native, congr) = {
        let e = rt.elab();
        let reserved = if e.m.find(name).is_none() { e.reserved_name(name) } else { None };
        let congr = matches!(reserved, Some(crate::elab::eqn_proofs::Reserved::CongrSimp(_) | crate::elab::eqn_proofs::Reserved::HCongr(..)));
        (reserved.is_some(), congr)
    };
    let parent = rt.elab().m.st_ref().names.prefix(name);
    if !native || super::env::hidden(rt, core_env, parent) {
        return rt.fallback(a);
    }
    match realize(rt, a[1] as O, a[2] as O, |e| e.realize_reserved(name))? {
        Ok(()) => {
            // Lean code that asks for a congruence theorem (`mkCongrSimpForConst?`, `mkHCongrWithArityForConst?`)
            // reads its argument kinds from `congrKindsExt` next: the action's `modifyEnv` in the caller's environment.
            let kinds = if congr { rt.elab().m.info().congr_kinds.get(&name).cloned() } else { None };
            if let Some(kinds) = kinds {
                super::env::publish_congr_kinds(rt, a[2] as O, name, &kinds)?;
            }
            Ok(io_ok(bx(0)) as u64)
        }
        Err(x) => super::boundary::ex_error(rt, x),
    }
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
    let state = a[core_arg + 1] as O;
    let core_env = unsafe { ctor_get(*cell_val(state), 0) };
    if rt.elab().m.find(name).is_none() || super::env::hidden(rt, core_env, name) {
        return rt.fallback(a);
    }
    match realize(rt, a[core_arg] as O, state, |e| query(e, name))? {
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
    let state = a[4] as O;
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    if !super::env::engine_environment(env) || super::env::hidden(rt, env, name) {
        return rt.fallback(a);
    }
    match realize(rt, a[3] as O, state, |e| e.generate_eqns(name))? {
        Ok(Some(names)) => {
            let names: Vec<_> = names.into_iter().map(|name| lean_name(&mut rt.host, name)).collect();
            let names = lean_rt::prims::array::mk_array(&names);
            Ok(io_ok(super::env::some(names)) as u64)
        }
        Ok(None) => Ok(io_ok(bx(0)) as u64),
        Err(e) => super::boundary::ex_error(rt, e),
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
}
