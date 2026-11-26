//! What the environment of Lean code has beyond the module's, in force for a native run the Lean code calls
//! (`evalTactic`, `elabTerm`, `synthInstance`, …): the entries Lean code added to the extensions, global, scoped or
//! local, and the instance view (`Leap.envOverlay`, `instances::view_change`). The native elaborator's
//! records and scope come back when the run returns, whatever it returns.
use crate::elab::lean_meta::lend::Lend as _;
use super::{env::State, MetaHost};
use crate::core::{Core, EntriesSaved};
use lean_rt::{interp::{R, Rt}, obj::*};
use std::rc::Rc;

type H<C> = MetaHost<C>;

pub(super) const UNIFICATION_HINT_EXTENSION: &str = "Lean.Meta.unificationHintExtension";

/// The calling environments whose additions the cache holds, at most.
const CACHED: usize = 4;

/// Environment records and scoped extension views in force for a callback.
#[derive(Default)]
pub(super) struct Additions {
    records: Vec<crate::record::Record>,
    instances: Option<Rc<crate::info::InstanceViewChange>>,
    hints: Option<crate::info::UnificationHintView>,
}

/// The additions of the latest calling environments (each retained), all of the same module environment.
#[derive(Default)]
pub(super) struct Cache {
    module_env: Option<State>,
    entries: Vec<(State, Rc<Additions>)>,
}

/// The native elaborator's state an `enter` replaced, and how many auxiliary registrations it had, for `leave`.
pub(super) struct Entered(Option<(EntriesSaved, usize)>);

/// Bring what `env` (borrowed) has beyond the module environment into force for a native run.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>, env: O) -> R<Entered> {
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    let module = rt.elab().module;
    let env0 = super::env::environment(rt, module)?;
    if env == env0.0 {
        return Ok(Entered(None));
    }
    let additions = additions(rt, env0, env)?;
    if additions.records.is_empty() && additions.instances.is_none() && additions.hints.is_none() {
        return Ok(Entered(None));
    }
    let e = rt.elab();
    let aux = e.aux_restore.len();
    Ok(Entered(Some((e.m.enter_entries(&additions.records, additions.instances.as_ref(), additions.hints.as_ref()), aux))))
}

/// Bring back the native elaborator's state `enter` replaced.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) {
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    if let Some((saved, aux)) = entered.0 {
        // The auxiliary declarations' registrations the native run made (a matcher's, sparse cases', reducibility)
        // stay with them.
        let e = rt.elab();
        let made = e.aux_registrations(aux);
        e.m.exit_entries(saved);
        e.restore_aux_registrations(made);
    }
}

/// Run `f` with what `env` (borrowed) has beyond the module environment in force, on every way out of `f`.
pub(super) fn with<C: Core, T>(rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let entered = enter(rt, env)?;
    let r = f(rt);
    leave(rt, entered);
    r
}

/// The additions of `env` (borrowed) to `env0`, the module environment: cached while the module environment stays.
fn additions<C: Core>(rt: &mut Rt<H<C>>, env0: State, env: O) -> R<Rc<Additions>> {
    let cache = &mut rt.host.overlays;
    if cache.module_env.as_ref().is_none_or(|m| m.0 != env0.0) {
        cache.entries.clear();
        cache.module_env = Some(env0.clone());
    }
    if let Some((_, a)) = cache.entries.iter().find(|(e, _)| e.0 == env) {
        return Ok(a.clone());
    }
    let changed = super::env::changed_overlay_extensions(rt, env0.0, env)?;
    let names: Vec<O> = changed.iter().map(|&(_, n, _)| { inc(n); n }).collect();
    let names = lean_rt::prims::array::mk_array(&names);
    let since = rt.elab().command_records;
    let recent = super::env::recent_entries(rt, since, env);
    let (recent, held) = match recent { Ok(r) => r, Err(e) => { dec(names); return Err(e); } };
    let f = rt.find_str("Leap.envOverlay").expect("Leap.envOverlay");
    let out = rt.call_borrowing(f, &[env0.0 as u64, env as u64, names as u64, recent.0 as u64, held.0 as u64, bx(0) as u64]);
    dec(names);
    let out = State(super::env::est_value(rt, out? as O, "Leap.envOverlay")?);
    let records = decode_records(rt, out.0)?;
    let instances = if changed.iter().any(|(name, _, _)| name == super::instances::EXTENSION) {
        super::instances::view_change(rt, env0.0, env)?.map(Rc::new)
    } else {
        None
    };
    let hints = if changed.iter().any(|(n, _, _)| n == UNIFICATION_HINT_EXTENSION) {
        hint_overlay(rt, env0.0, env)?
    } else {
        None
    };
    let a = Rc::new(Additions { records, instances, hints });
    inc(env);
    let cache = &mut rt.host.overlays;
    if cache.entries.len() == CACHED {
        cache.entries.remove(0);
    }
    cache.entries.push((State(env), a.clone()));
    Ok(a)
}

fn decode_records<C: Core>(rt: &mut Rt<H<C>>, records: O) -> R<Vec<crate::record::Record>> {
    (0..unsafe { array_size(records) }).map(|i| {
        let names = &mut rt.elab().m.st().names;
        crate::record::Record::from_json(names, &crate::json::J::parse(unsafe { str_ref(array_get(records, i)) }))
            .map_err(|e| lean_rt::interp::Trap(format!("Leap.envOverlay: {e}")))
    }).collect()
}

fn decode_names<C: Core>(rt: &mut Rt<H<C>>, names: O) -> Vec<crate::name::Name> {
    (0..unsafe { array_size(names) }).map(|i| super::syntax::native_name(&mut rt.host, unsafe { array_get(names, i) })).collect()
}

fn hint_overlay<C: Core>(rt: &mut Rt<H<C>>, base: O, env: O) -> R<Option<crate::info::UnificationHintView>> {
    let f = rt.find_str("Leap.unificationHintOverlay").expect("Leap.unificationHintOverlay");
    let view = State(rt.call_borrowing(f, &[base as u64, env as u64])? as O);
    if is_scalar(view.0) {
        return Ok(None);
    }
    Ok(Some(decode_hint_view(rt, unsafe { ctor_get(view.0, 0) })))
}

pub(super) fn hint_scope_views<C: Core>(
    rt: &mut Rt<H<C>>, base: O, env: O,
) -> R<Vec<(usize, crate::info::UnificationHintView)>> {
    let f = rt.find_str("Leap.unificationHintScopeViews").expect("Leap.unificationHintScopeViews");
    let views = State(rt.call_borrowing(f, &[base as u64, env as u64])? as O);
    (0..unsafe { array_size(views.0) }).map(|i| {
        let pair = unsafe { array_get(views.0, i) };
        let depth = super::nat(unsafe { ctor_get(pair, 0) }, "unification hint scope depth out of range")?;
        Ok((depth, decode_hint_view(rt, unsafe { ctor_get(pair, 1) })))
    }).collect()
}

fn decode_hint_view<C: Core>(rt: &mut Rt<H<C>>, pair: O) -> crate::info::UnificationHintView {
    let (entries, active) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
    let active = decode_names(rt, active);
    let entries = (0..unsafe { array_size(entries) }).map(|i| {
        let pair = unsafe { array_get(entries, i) };
        let name = super::syntax::native_name(&mut rt.host, unsafe { ctor_get(pair, 0) });
        let keys = unsafe { ctor_get(pair, 1) };
        let keys = (0..unsafe { array_size(keys) })
            .map(|i| unsafe { str_ref(array_get(keys, i)) }.to_string()).collect();
        (name, keys)
    }).collect();
    crate::info::UnificationHintView { entries, active }
}
