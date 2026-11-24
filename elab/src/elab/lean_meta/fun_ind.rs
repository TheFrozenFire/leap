//! Re-entry for source-defined functional principles. Imported recursion metadata stays in Lean's extension states.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ctx, Transparency};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use lean_rt::typed::Erased;
use lean_rt::prims::sys::io_ok;

// `getFunInduct? (unfolding) (cases) (declName)` and the Core context, state reference and world.
fn get_fun_induct_in<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    let name = native_name(&mut rt.host, a[2] as O);
    let core_env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
    if env::hidden(rt, core_env, name) {
        return Ok(io_ok(bx(0)) as u64);
    }
    let cases = a[1] != 0;
    let native = {
        let e = rt.elab();
        e.m.find(name).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. }))
            && (cases || e.rec_eqn_infos.contains_key(&name))
    };
    if !native {
        // Retain Lean's imported extension lookup and its reserved-name actions.
        return rt.fallback(a);
    }
    let unfolding = a[0] != 0;
    let suffix = match (cases, unfolding) {
        (false, false) => "induct",
        (false, true) => "induct_unfolding",
        (true, false) => "fun_cases",
        (true, true) => "fun_cases_unfolding",
    };
    let (principle, added, replays, success) = super::boundary::for_core_state(rt, a[4] as O, |rt| {
        let e = rt.elab();
        let principle = e.m.st().names.str(name, suffix);
        let consts = e.effects.consts.len();
        let aux = e.aux_decls.len();
        let replayed = e.replayed.len();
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
        let replays: Vec<_> = { let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
        (principle, added, replays, result.is_ok() && e.m.find(principle).is_some())
    })?;
    env::added_constants(rt, &added, a[4] as O);
    env::replayed_constants(rt, &replays, a[4] as O)?;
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

lean_rt::prim! {
    /// `getFunInduct? (unfolding) (cases) (declName)` in `CoreM`.
    fn get_fun_induct[C: Core](rt: MetaHost<C>, unfolding: u8, cases: u8, name: Obj, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        super::owned(get_fun_induct_in(rt, &[unfolding as u64, cases as u64, name.borrow().raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("Lean.Meta.getFunInduct?", get_fun_induct::<C>());
}
