//! Discrimination-tree key construction after Lean's root-sensitive reduction.
use super::*;

fn result(kind: u8, fields: &[O], args: &[O]) -> u64 {
    unsafe {
        let key = if fields.is_empty() { bx(kind as usize) } else {
            let key = alloc_ctor(kind, fields.len(), 0);
            for (i, &field) in fields.iter().enumerate() { inc(field); ctor_set(key, i, field); }
            key
        };
        for &arg in args { inc(arg); }
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, key);
        ctor_set(pair, 1, lean_rt::prims::array::mk_array(args));
        lean_rt::prims::sys::io_ok(pair) as u64
    }
}

fn stuck<C: Core>(rt: &mut Rt<H<C>>) -> R<u64> {
    let exception = rt.call(rt.host.fns.mk_stuck_exception, &[bx(0) as u64])? as O;
    unsafe {
        let error = alloc_ctor(1, 1, 0);
        ctor_set(error, 0, exception);
        Ok(error as u64)
    }
}

lean_rt::prim! {
    /// `getKeyArgs (e) (isMatch) (root)` in `MetaM`.
    pub(super) fn key_args[C: Core](rt: H<C>, e: Obj, is_match: u8, root: u8, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [e.borrow().raw() as u64, is_match as u64, root as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64];
        super::super::owned(key_args_in(rt, &a))
    }
}

/// `getKeyArgs`'s arguments, which it borrows.
pub(super) fn key_args_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let [reduce, numeral, matcher, recursor, read_only] = rt.host.fns.discr_keys;
    let mut call = [0; 7];
    call[..2].copy_from_slice(&[a[0], a[2]]);
    call[2..].copy_from_slice(&a[3..]);
    let reduced = Held(rt.call_borrowing(reduce, &call)? as O);
    unsafe {
        if tag(reduced.0) != 0 { return Ok(reduced.result()); }
        let e = ctor_get(reduced.0, 0);
        if a[2] == 0 {
            let literal = Held(rt.call_borrowing(numeral, &[e as u64])? as O);
            if !is_scalar(literal.0) { return Ok(result(2, &[ctor_get(literal.0, 0)], &[])); }
        }
        let mut head = e;
        let mut args = Vec::new();
        while terms::tag_of(rt, unsafe { Ref::from_raw(head) })? == 5 {
            args.push(terms::field(rt, unsafe { Ref::from_raw(head) }, 1)?.raw());
            head = terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw();
        }
        let kind = terms::tag_of(rt, unsafe { Ref::from_raw(head) })?;
        match kind {
            9 => Ok(result(2, &[terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw()], &[])),
            4 => {
                let name = terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw();
                let config = ctor_get(ctor_get(a[3] as O, 0), 0);
                if *ctor_scalar(config, 0, 4) != 0 && (super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(e) })? >> 41) & 1 != 0 {
                    let env = ctor_get(*cell_val(a[6] as O), 0);
                    if rt.call_borrowing(rt.host.fns.unfold_queries[0], &[env as u64, name as u64])? == 0 { return stuck(rt); }
                    let info = Held(rt.call_borrowing(matcher, &[env as u64, e as u64])? as O);
                    if !is_scalar(info.0) {
                        let info = ctor_get(info.0, 0);
                        let first = ctor_get(info, 0);
                        let count = ctor_get(info, 1);
                        // A discriminant slice clips at the spine's length, including unbounded Nat indices.
                        let start = if is_scalar(first) { unbx(first).saturating_add(1) } else { usize::MAX };
                        let end = if is_scalar(count) { start.saturating_add(unbx(count)) } else { usize::MAX };
                        let len = args.len();
                        for i in start.min(len)..end.min(len) {
                            if (super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(args[len - 1 - i]) })? >> 41) & 1 != 0 { return stuck(rt); }
                        }
                    } else if rt.call_borrowing(recursor, &[env as u64, name as u64])? != 0 { return stuck(rt); }
                }
                Ok(result(4, &[name, bx(args.len())], &args))
            }
            1 => Ok(result(3, &[terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw(), bx(args.len())], &args)),
            2 => {
                if a[1] != 0 { return Ok(result(1, &[], &[])); }
                let config = ctor_get(ctor_get(a[3] as O, 0), 0);
                if *ctor_scalar(config, 0, 4) != 0 { return Ok(result(0, &[], &[])); }
                let mut call = [0; 6];
                call[0] = terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw() as u64;
                call[1..].copy_from_slice(&a[3..]);
                let answer = Held(rt.call_borrowing(read_only, &call)? as O);
                if tag(answer.0) != 0 { return Ok(answer.result()); }
                Ok(result(if ctor_get(answer.0, 0) == bx(1) { 1 } else { 0 }, &[], &[]))
            }
            11 => {
                let mut extra = Vec::with_capacity(args.len() + 1);
                extra.push(terms::field(rt, unsafe { Ref::from_raw(head) }, 2)?.raw());
                extra.extend_from_slice(&args);
                Ok(result(6, &[terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw(), terms::field(rt, unsafe { Ref::from_raw(head) }, 1)?.raw(), bx(args.len())], &extra))
            }
            7 => Ok(result(5, &[], &[terms::field(rt, unsafe { Ref::from_raw(head) }, 1)?.raw()])),
            _ => Ok(result(1, &[], &[])),
        }
    }
}
