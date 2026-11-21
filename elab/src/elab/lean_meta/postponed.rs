//! Postponed universe constraints shared by the native solver and Lean's `Meta.State`.
use super::{handles, MetaHost};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{Postponed, PostponedOrigin};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use std::borrow::Cow;
use std::rc::Rc;

/// `Meta.State.postponed`, a `PersistentArray`.
const POSTPONED: usize = 3;

pub(super) fn extend_roots(m: &mut impl Core, roots: &mut Cow<'_, [Expr]>) {
    let levels: Vec<_> = m.postponed_levels().iter().map(|p| (p.lhs, p.rhs)).collect();
    for (lhs, rhs) in levels {
        roots.to_mut().push(m.st().sort(lhs));
        roots.to_mut().push(m.st().sort(rhs));
    }
}

pub(super) fn decode<C: Core>(rt: &mut Rt<MetaHost<C>>, entries: Ref<'_>) -> R<Vec<Postponed>> {
    super::boundary::objs(entries.raw()).iter().map(|&entry| {
        let entry = unsafe { Ref::from_raw(entry) };
        Ok(Postponed {
            lhs: handles::to_level(&mut rt.host, entry.field(1))?,
            rhs: handles::to_level(&mut rt.host, entry.field(2))?,
            origin: Some(Rc::new(PostponedOrigin { reference: entry.field(0).to_owned(), context: entry.field(3).to_owned() })),
        })
    }).collect()
}

pub(super) fn encode<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entries: &[Postponed], reference: Ref<'_>, context: Ref<'_>,
) -> Obj {
    Obj::array(entries.iter().map(|entry| {
        let (reference, context) = match &entry.origin {
            Some(origin) => (origin.reference.clone(), origin.context.clone()),
            None => (reference.to_owned(), context.to_owned()),
        };
        let lhs = handles::level(&mut rt.host, entry.lhs);
        let rhs = handles::level(&mut rt.host, entry.rhs);
        Obj::ctor(0, [reference, lhs, rhs, context], 0)
    }))
}

/// `PersistentArray.size` is its third object field, a `Nat`.
fn is_empty(entries: O) -> bool {
    unsafe { ctor_get(entries, 2) == bx(0) }
}

pub(super) fn read_state<C: Core>(rt: &mut Rt<MetaHost<C>>, state: O) -> R<Vec<Postponed>> {
    let entries = unsafe { ctor_get(*cell_val(state), POSTPONED) };
    if is_empty(entries) {
        return Ok(Vec::new());
    }
    let f = super::fun(rt, "Leap.postponedToArray");
    let entries = unsafe { Obj::from_raw(rt.call_borrowing(f, &[entries as u64])? as O) };
    decode(rt, entries.borrow())
}

pub(super) fn write_state<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: O, entries: &[Postponed], core_ctx: O, meta_ctx: O,
) -> R<()> {
    let current = unsafe { ctor_get(*cell_val(state), POSTPONED) };
    if entries.is_empty() && is_empty(current) {
        return Ok(());
    }
    let reference = if entries.iter().any(|entry| entry.origin.is_none()) {
        let f = super::fun(rt, "Leap.coreReference");
        unsafe { Obj::from_raw(rt.call_borrowing(f, &[core_ctx as u64])? as O) }
    } else {
        Obj::scalar(0)
    };
    let context = unsafe { Ref::from_raw(ctor_get(meta_ctx, super::boundary::MCTX_DEF_EQ_CONTEXT)) };
    let entries = encode(rt, entries, reference.borrow(), context);
    let f = super::fun(rt, "Leap.postponedFromArray");
    let value = rt.call(f, &[entries.into_raw() as u64])? as O;
    unsafe {
        let old = *cell_val(state);
        let updated = if is_exclusive(old) { old } else { copy_ctor(old) };
        if updated != old {
            dec(old);
        }
        dec(ctor_get(updated, POSTPONED));
        ctor_set(updated, POSTPONED, value);
        *cell_val(state) = updated;
    }
    Ok(())
}
