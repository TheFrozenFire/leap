//! Re-entry for source-defined functional principles. Imported recursion metadata stays in Lean's extension states.
use super::{MetaHost, env};
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ctx, Transparency};
use lean_rt::images::mk_name;
use lean_rt::interp::{Own, R, Rt};
use lean_rt::obj::*;
use lean_rt::prims::sys::io_ok;

// `getFunInduct? (unfolding) (cases) (declName)` and the Core context, state reference and world.
fn get_fun_induct<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[2] as O);
    let core_env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
    if env::hidden(rt, core_env, name) {
        return Ok(io_ok(bx(0)) as u64);
    }
    let cases = a[1] != 0;
    let native = {
        let e = rt.host.elab();
        e.m.find(name).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. }))
            && (cases || e.rec_eqn_infos.contains_key(&name))
    };
    if !native {
        // Retain Lean's imported extension lookup and its reserved-name actions.
        let f = rt.fun_id(mk_name("Lean.Meta.getFunInduct?"));
        for &v in &a[2..5] { inc(v as O); }
        return rt.call_ir(f, a);
    }
    let unfolding = a[0] != 0;
    let suffix = match (cases, unfolding) {
        (false, false) => "induct",
        (false, true) => "induct_unfolding",
        (true, false) => "fun_cases",
        (true, true) => "fun_cases_unfolding",
    };
    let (principle, added, success) = {
        let e = rt.host.elab();
        let principle = e.m.st().names.str(name, suffix);
        let consts = e.effects.consts.len();
        let aux = e.aux_decls.len();
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        e.m.set_lctx(Ctx(0));
        e.m.set_transparency(Transparency::Default);
        e.m.enter_depth();
        let result = e.realize_reserved(principle);
        e.m.exit_depth();
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        let mut added: Vec<_> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        (principle, added, result.is_ok() && e.m.find(principle).is_some())
    };
    env::added_constants(rt, &added, a[4] as O);
    let result = if success {
        let name = lean_name(&mut rt.host, principle);
        inc(name);
        unsafe {
            let some = alloc_ctor(1, 1, 0);
            ctor_set(some, 0, name);
            some
        }
    } else {
        bx(0)
    };
    Ok(io_ok(result) as u64)
}

// `PartialFixpoint.isInductName (env) (name)`: a principle of a source-defined fixpoint the engine names as Lean's
// predicate does; Lean's own for an imported one.
fn is_induct_name<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[1] as O);
    if rt.host.elab().reserved_fixpoint_induct_name(name).is_some() {
        return Ok(1);
    }
    let f = rt.fun_id(mk_name("Lean.Elab.PartialFixpoint.isInductName"));
    for &v in &a[..2] { inc(v as O); }
    rt.call_ir(f, a)
}

// `PartialFixpoint.deriveInduction (name) (isMutual) (strong)` in `MetaM`: the engine's derivation of a
// source-defined fixpoint's principle, its constants added to the caller's environment; Lean's own otherwise.
fn derive_induction<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[0] as O);
    let (mutual, strong) = (a[1] != 0, a[2] != 0);
    let native = !strong && rt.host.elab().pf_eqn_infos.contains_key(&name);
    if !native {
        let f = rt.fun_id(mk_name("Lean.Elab.PartialFixpoint.deriveInduction"));
        for &v in [a[0]].iter().chain(&a[3..7]) { inc(v as O); }
        return rt.call_ir(f, a);
    }
    let (added, result) = {
        let e = rt.host.elab();
        let consts = e.effects.consts.len();
        let aux = e.aux_decls.len();
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        e.m.set_lctx(Ctx(0));
        e.m.set_transparency(Transparency::Default);
        e.m.enter_depth();
        let result = e.derive_fixpoint_induction(name, mutual);
        e.m.exit_depth();
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        let mut added: Vec<_> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        (added, result)
    };
    env::added_constants(rt, &added, a[6] as O);
    match result {
        Ok(()) => Ok(io_ok(bx(0)) as u64),
        Err(x) => Err(lean_rt::interp::Trap(format!("deriveInduction: {x:?}"))),
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over("Lean.Meta.getFunInduct?", get_fun_induct::<C>, Own::Borrow);
    rt.over("Lean.Elab.PartialFixpoint.isInductName", is_induct_name::<C>, Own::Borrow);
    rt.over("Lean.Elab.PartialFixpoint.deriveInduction", derive_induction::<C>, Own::Borrow);
}
