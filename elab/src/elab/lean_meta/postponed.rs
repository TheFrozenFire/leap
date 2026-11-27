//! Postponed universe constraints shared by the native solver and Lean's `Meta.State`.
use super::{handles, state, syntax, Meta, MetaHost};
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
    for entry in m.postponed_levels().to_vec() {
        entry.extend_roots(m, roots);
    }
}

pub(super) fn decode<C: Core>(rt: &mut Rt<MetaHost<C>>, entries: Ref<'_>) -> R<Vec<Postponed>> {
    super::boundary::objs(entries.raw()).iter().map(|&entry| {
        let entry = unsafe { Ref::from_raw(entry) };
        Ok(Postponed {
            lhs: handles::to_level(&mut rt.host, entry.field(1))?,
            rhs: handles::to_level(&mut rt.host, entry.field(2))?,
            origin: Rc::new(PostponedOrigin::Lean { reference: entry.field(0).to_owned(), context: entry.field(3).to_owned() }),
        })
    }).collect()
}

pub(super) fn encode<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entries: &[Postponed], caller: Option<(Ref<'_>, Ref<'_>)>,
) -> R<Obj> {
    let entries = entries.iter().map(|entry| encode_entry(rt, entry, caller)).collect::<R<Vec<_>>>()?;
    Ok(Obj::array(entries.into_iter()))
}

pub(super) fn encode_entry<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entry: &Postponed, caller: Option<(Ref<'_>, Ref<'_>)>,
) -> R<Obj> {
    let (reference, context) = match entry.origin.as_ref() {
        PostponedOrigin::Lean { reference, context } => (reference.clone(), context.clone()),
        PostponedOrigin::Native { reference, context } => {
            let reference = caller.map_or_else(
                || unsafe { Obj::from_raw(syntax::to_lean(&mut rt.host, reference)) },
                |(reference, _)| reference.to_owned(),
            );
            let context = match context {
                Some(ctx) => {
                    let lctx = unsafe { Ref::from_raw(state::lean_lctx(rt, ctx.local)?) }.to_owned();
                    let insts = unsafe { Ref::from_raw(state::lean_insts(rt, ctx.local)?) }.to_owned();
                    let lhs = handles::expr(&mut rt.host, ctx.lhs);
                    let rhs = handles::expr(&mut rt.host, ctx.rhs);
                    Obj::ctor(1, [Obj::ctor(0, [lhs, rhs, lctx, insts], 0)], 0)
                }
                None => caller.map_or_else(|| Obj::scalar(0), |(_, context)| context.to_owned()),
            };
            (reference, context)
        }
    };
    let lhs = handles::level(&mut rt.host, entry.lhs);
    let rhs = handles::level(&mut rt.host, entry.rhs);
    Ok(Obj::ctor(0, [reference, lhs, rhs, context], 0))
}

impl<C: Core> super::super::Elab<C> {
    pub(in crate::elab) fn universe_constraint_reference(&mut self, entry: &Postponed) -> crate::meta::R<crate::syntax::Syntax> {
        match entry.origin.as_ref() {
            PostponedOrigin::Native { reference, .. } => Ok(reference.clone()),
            PostponedOrigin::Lean { reference, .. } => {
                let mut meta = Meta::enter(self).expect("a Lean universe constraint has a runtime");
                syntax::of_lean(&mut meta.rt.host, reference.borrow().raw()).map_err(|e| crate::meta::Ex::error(e.0))
            }
        }
    }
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
    let reference = if entries.iter().any(|entry| matches!(entry.origin.as_ref(), PostponedOrigin::Native { .. })) {
        let f = super::fun(rt, "Leap.coreReference");
        Some(unsafe { Obj::from_raw(rt.call_borrowing(f, &[core_ctx as u64])? as O) })
    } else {
        None
    };
    let context = unsafe { Ref::from_raw(ctor_get(meta_ctx, super::boundary::MCTX_DEF_EQ_CONTEXT)) };
    let entries = encode(rt, entries, reference.as_ref().map(|reference| (reference.borrow(), context)))?;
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
