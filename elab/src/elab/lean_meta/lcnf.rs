//! Faster equivalents of the compiler's own (LCNF) helpers: each computes what its Lean code computes, by the same
//! algorithm, and runs the Lean code itself for the work it does not replace.
use super::{MetaHost, Rt};
use crate::core::Core;
use lean_rt::interp::R;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

/// `FixedParams.evalApp`'s loop over the analyzed declarations, `for decl in (← read).decls do if declName == decl.name
/// then …`, as the compiler specializes it: `(declName, args, decls, size, i, b, ctx, state)` with `EStateM`'s result.
const EVAL_APP_LOOP: &str =
    "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.Lean.Compiler.LCNF.FixedParams.evalApp.spec_5";

/// The positions of an array of declarations by their names' hashes. It holds a reference to the array, which is
/// therefore never updated in place nor freed while indexed: the same address is the same declarations.
struct Index {
    decls: O,
    by_hash: FxHashMap<u64, SmallVec<[u32; 1]>>,
}

impl Drop for Index {
    fn drop(&mut self) { dec(self.decls); }
}

thread_local! {
    /// The declarations last indexed: one analysis reads the same array for every call it evaluates.
    static INDEX: RefCell<Option<Index>> = const { RefCell::new(None) };
}

/// The name of declaration `d` (`d.name`: `Decl` extends `Signature`, whose first field is the name), unless a field
/// is a host object or the field read is not a name (another layout of `Decl`), for which the loop's body compares.
unsafe fn decl_name(d: O) -> Option<O> {
    unsafe {
        if is_scalar(d) || tag(d) == EXTERNAL { return None; }
        let signature = ctor_get(d, 0);
        if is_scalar(signature) || tag(signature) == EXTERNAL { return None; }
        let name = ctor_get(signature, 0);
        // `Name.anonymous` is the scalar 0; `.str` and `.num` are constructors 1 and 2 with two fields and the hash.
        let is_name = if is_scalar(name) { name == bx(0) } else { matches!(tag(name), 1 | 2) && ctor_num_objs(name) == 2 };
        is_name.then_some(name)
    }
}

/// The positions `k` in `start..size` of `decls` (borrowed) whose declaration is named `name`, in order, or `None` when
/// a declaration has a field the index cannot read.
fn matching(index: &mut Option<Index>, decls: O, name: O, start: usize, size: usize) -> Option<SmallVec<[u32; 1]>> {
    if index.as_ref().is_none_or(|i| i.decls != decls) {
        let mut by_hash: FxHashMap<u64, SmallVec<[u32; 1]>> = FxHashMap::default();
        for k in 0..unsafe { array_size(decls) } {
            let n = unsafe { decl_name(array_get(decls, k))? };
            by_hash.entry(lean_rt::name::name_hash(unsafe { Ref::from_raw(n) })).or_default().push(k as u32);
        }
        inc(decls);
        *index = Some(Index { decls, by_hash });
    }
    let index = index.as_ref().unwrap();
    let name = unsafe { Ref::from_raw(name) };
    let candidates = index.by_hash.get(&lean_rt::name::name_hash(name)).map_or(&[][..], |c| &c[..]);
    Some(candidates.iter().copied().filter(|&k| {
        (start..size).contains(&(k as usize))
            && lean_rt::name::name_eq(name, unsafe { Ref::from_raw(decl_name(array_get(decls, k as usize)).unwrap()) })
    }).collect())
}

lean_rt::prim! {
    /// The loop through the declarations named `declName` alone: each runs the loop's own body (its IR, from that
    /// position to the next), and the others leave the state as the body would.
    fn eval_app_loop[C: Core](rt: MetaHost<C>, name: Obj, args: Ref<Any>, decls: Ref<Any>, size: usize, start: usize,
        b: Obj, ctx: Ref<Any>, state: Obj) -> Obj {
        let f = rt.current();
        let (name, args, decls, ctx, b, mut state) = (name.into_raw(), args.raw(), decls.raw(), ctx.raw(), b.into_raw(), state.into_raw());
        // Without an index, each position runs the body, which compares the names itself.
        let found = INDEX.with(|i| matching(&mut i.borrow_mut(), decls, name, start, size))
            .unwrap_or_else(|| (start as u32..size.max(start) as u32).collect());
        for k in found {
            inc(name);
            // The body at `k`, whose loop ends at `k + 1`.
            let one = [name as u64, args as u64, decls as u64, k as u64 + 1, k as u64, bx(0) as u64, ctx as u64, state as u64];
            let r = rt.call_ir(f, &one)? as O;
            // `EStateM.Result.ok a s` or `.error e s`.
            if unsafe { tag(r) } != 0 {
                dec(name);
                dec(b);
                return Ok(unsafe { Obj::from_raw(r) });
            }
            state = unsafe { ctor_get(r, 1) };
            inc(state);
            dec(r);
        }
        dec(name);
        // Each visited position yields `PUnit.unit`; none leaves `b`.
        let b = if start < size { dec(b); bx(0) } else { b };
        Ok(unsafe { Obj::from_raw(super::env::mk(0, &[b, state], 0)) })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed(EVAL_APP_LOOP, eval_app_loop::<C>());
}
