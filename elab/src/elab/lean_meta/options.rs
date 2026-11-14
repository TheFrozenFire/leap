//! Options at native/Lean entry points and re-entry: source scopes extend the enclosing Lean snapshot.
use super::{MetaHost, env};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::interp::{Own, R, Rt};
use lean_rt::obj::*;
use std::cell::Cell;

thread_local! {
    // Native elaboration re-enters the interpreter through its thread-local pointer. Keep this snapshot
    // outside the borrowed runtime so its installation remains observable across native calls.
    static INHERITED: Cell<Option<(O, usize)>> = const { Cell::new(None) };
}

/// `OptionDecls` uses a name tree ordered by `Name.quickCmp`; read its current root on every query.
fn declaration<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> R<u64> {
    let registry = env::State(rt.call(rt.host.fns.option_registry[0], &[args[1]])? as O);
    unsafe {
        if tag(registry.0) != 0 { inc(registry.0); return Ok(registry.0 as u64); }
        let mut tree = ctor_get(registry.0, 0);
        while !is_scalar(tree) {
            match lean_rt::name::name_quick_cmp(args[0] as O, ctor_get(tree, 1)) {
                std::cmp::Ordering::Less => tree = ctor_get(tree, 3),
                std::cmp::Ordering::Greater => tree = ctor_get(tree, 4),
                std::cmp::Ordering::Equal => {
                    let value = ctor_get(tree, 2);
                    inc(value);
                    return Ok(lean_rt::prims::sys::io_ok(value) as u64);
                }
            }
        }
        let name = env::State(rt.call_borrowing(rt.host.fns.option_registry[1], &[args[0], 1])? as O);
        Ok(lean_rt::prims::sys::io_error_msg(&format!("Unknown option `{}`", str_ref(name.0))) as u64)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over("Lean.getOptionDecl", declaration, Own::Borrow);
}

/// Options used when importing the module, before any source command changes them.
pub(super) fn imported<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<O> {
    let base = rt.call(rt.host.fns.options_empty, &[])? as O;
    let entries = rt.host.elab().project_options.clone();
    extend(rt, base, &entries)
}

/// The caller's owned options, including source scopes added since the enclosing native entry.
pub(super) fn caller<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<u64> {
    let (base, from) = match INHERITED.get() {
        Some((base, from)) => { inc(base); (base, from) }
        None => (imported(rt)?, 0),
    };
    let entries: Vec<_> = rt.host.elab().scope.options.iter().skip(from).cloned().collect();
    extend(rt, base, &entries).map(|o| o as u64)
}

fn extend<C: Core>(rt: &mut Rt<MetaHost<C>>, base: O, entries: &[(String, String)]) -> R<O> {
    if entries.is_empty() { return Ok(base); }
    let entries: Vec<O> = entries.iter().map(|(key, value)| unsafe {
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, mk_string(key));
        ctor_set(pair, 1, mk_string(value));
        pair
    }).collect();
    let entries = lean_rt::prims::array::mk_array(&entries);
    let out = rt.call(rt.host.fns.scope_options, &[base as u64, entries as u64, bx(0) as u64])? as O;
    env::est_value(rt, out, "environment options")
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
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn option_declarations_match_lean_for_registered_and_unknown_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let registry = env::State(rt.call(rt.host.fns.option_registry[0], &[0]).unwrap() as O);
            let mut pending = vec![unsafe { ctor_get(registry.0, 0) }];
            let mut names = Vec::new();
            while let Some(tree) = pending.pop() {
                if is_scalar(tree) { continue; }
                unsafe {
                    names.push(env::State::retain(ctor_get(tree, 1)));
                    pending.extend([ctor_get(tree, 3), ctor_get(tree, 4)]);
                }
            }
            assert!(names.len() > 100);
            names.extend(["", "unknown option.with spaces", "unregistered.λ", "unregistered.0"].map(|n| env::State(lean_rt::images::mk_name(n))));
            let function = super::super::fun(rt, "Lean.getOptionDecl");
            for name in names {
                let args = [name.0 as u64, 0];
                for (p, &arg) in rt.fns[function as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                }
                let expected = env::State(rt.call_ir(function, &args).unwrap() as O);
                let actual = env::State(declaration(rt, &args).unwrap() as O);
                unsafe {
                    assert_eq!(tag(expected.0), tag(actual.0));
                    let (a, b) = (ctor_get(expected.0, 0), ctor_get(actual.0, 0));
                    if tag(expected.0) == 0 { assert_eq!(a, b); }
                    else {
                        assert_eq!(tag(a), tag(b));
                        assert_eq!(str_bytes(ctor_get(a, 0)), str_bytes(ctor_get(b, 0)));
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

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
