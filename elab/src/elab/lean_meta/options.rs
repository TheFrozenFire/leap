//! Options at native/Lean entry points and re-entry: source scopes extend the enclosing Lean snapshot.
use super::{MetaHost, env};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;

/// The caller's owned options, including source options added since the enclosing native entry.
pub(super) fn caller<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<u64> {
    let (base, from) = match rt.host.core_options {
        Some((base, from)) => { inc(base); (base, from) }
        None => (rt.call(rt.host.fns.options_empty, &[])? as O, 0),
    };
    let entries: Vec<_> = rt.host.elab().scope.options.iter().skip(from).cloned().collect();
    if entries.is_empty() { return Ok(base as u64) }
    let entries: Vec<O> = entries.iter().map(|(key, value)| unsafe {
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, mk_string(key));
        ctor_set(pair, 1, mk_string(value));
        pair
    }).collect();
    let entries = lean_rt::prims::array::mk_array(&entries);
    let out = rt.call(rt.host.fns.scope_options, &[base as u64, entries as u64, bx(0) as u64])? as O;
    env::est_value(rt, out, "the caller's options").map(|o| o as u64)
}

/// Execute native work with an owned option snapshot; restore the enclosing snapshot on every result.
pub(super) fn with_inherited<C: Core, T>(rt: &mut Rt<MetaHost<C>>, opts: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let from = rt.host.elab().scope.options.len();
    let outer = rt.host.core_options.replace((opts, from));
    let result = f(rt);
    rt.host.core_options = outer;
    dec(opts);
    result
}

/// A native elaborator call made from CoreM retains both the Core state and its reader's options.
pub(super) fn with_core<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: O, state: O, f: impl FnOnce(&mut Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    inc(ctx);
    let opts = rt.call(rt.host.fns.core_options, &[ctx as u64])? as O;
    let outer = rt.host.core_state.replace(state);
    let result = with_inherited(rt, opts, |rt| f(rt.host.elab()));
    rt.host.core_state = outer;
    Ok(result)
}
