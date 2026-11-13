//! Options at native/Lean entry points and re-entry: source scopes extend the enclosing Lean snapshot.
use super::{MetaHost, env};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use std::cell::Cell;

thread_local! {
    // Native elaboration re-enters the interpreter through its thread-local pointer. Keep this snapshot
    // outside the borrowed runtime so its installation remains observable across native calls.
    static INHERITED: Cell<Option<(O, usize)>> = const { Cell::new(None) };
}

/// The caller's owned options, including source options added since the enclosing native entry.
pub(super) fn caller<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<u64> {
    let (base, from) = match INHERITED.get() {
        Some((base, from)) => { inc(base); (base, from) }
        None => (rt.call(rt.host.fns.options_empty, &[])? as O, 0),
    };
    let mut entries: Vec<(String, String)> = Vec::new();
    // Lake builds a `module` file with its code generation postponed to `leanir` (`-Dcompiler.postponeCompile=true`).
    if INHERITED.get().is_none() && super::file_build() && rt.host.elab().module_file {
        entries.push(("compiler.postponeCompile".into(), "true".into()));
    }
    entries.extend(rt.host.elab().scope.options.iter().skip(from).cloned());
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
    with_snapshot(opts, from, || f(rt))
}

fn with_snapshot<T>(opts: O, from: usize, f: impl FnOnce() -> T) -> T {
    let outer = INHERITED.replace(Some((opts, from)));
    let result = f();
    INHERITED.set(outer);
    dec(opts);
    result
}

/// A native elaborator call made from CoreM retains both the Core state and its reader's options.
pub(super) fn with_core<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: O, state: O, f: impl FnOnce(&mut Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    inc(ctx);
    let opts = rt.call(rt.host.fns.core_options, &[ctx as u64])? as O;
    let outer = rt.host.core_state.replace(state);
    // The native elaborator names auxiliary declarations with the caller's generator, and gives it back advanced.
    super::boundary::decl_ngen_from_core(&mut rt.host, state)?;
    let result = with_inherited(rt, opts, |rt| f(rt.host.elab()));
    super::boundary::decl_ngen_to_core(&mut rt.host, state);
    rt.host.core_state = outer;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_native_entries_restore_options_after_error() {
        assert_eq!(INHERITED.get(), None);
        let outer = (bx(10), 3);
        let inner = (bx(20), 5);
        let result: Result<(), &str> = with_snapshot(outer.0, outer.1, || {
            assert_eq!(INHERITED.get(), Some(outer));
            let result: Result<(), &str> = with_snapshot(inner.0, inner.1, || {
                assert_eq!(INHERITED.get(), Some(inner));
                Err("failed native elaboration")
            });
            assert_eq!(INHERITED.get(), Some(outer));
            result
        });
        assert_eq!(result, Err("failed native elaboration"));
        assert_eq!(INHERITED.get(), None);
    }
}
