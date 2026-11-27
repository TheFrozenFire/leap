//! Lean core E-matching argument dispatch.
use super::*;

fn call<C: Core>(rt: &mut Rt<H<C>>, index: usize, values: &[u64], context: &[u64]) -> R<O> {
    let mut args = [0; 14];
    args[..values.len()].copy_from_slice(values);
    args[values.len()..values.len() + context.len()].copy_from_slice(context);
    rt.call_borrowing(rt.host.fns.ematch[index], &args[..values.len() + context.len()]).map(|o| o as O)
}

fn some_choice(c: O) -> u64 {
    unsafe {
        inc(c);
        let some = alloc_ctor(1, 1, 0);
        ctor_set(some, 0, c);
        lean_rt::prims::sys::io_ok(some) as u64
    }
}

fn constraint(c: O, kind: u8, gen_info: Option<O>, p: O, k: Option<O>, e: O) -> u64 {
    unsafe {
        let gen_info = match gen_info {
            None => bx(0),
            Some(info) => {
                let some = alloc_ctor(1, 1, 0);
                inc(info); ctor_set(some, 0, info); some
            }
        };
        let cnstr = alloc_ctor(kind, if kind == 0 { 3 } else { 4 }, 0);
        ctor_set(cnstr, 0, gen_info);
        inc(p); ctor_set(cnstr, 1, p);
        if let Some(k) = k { inc(k); ctor_set(cnstr, 2, k); }
        inc(e); ctor_set(cnstr, if kind == 0 { 2 } else { 3 }, e);
        let result = copy_ctor(c);
        let cons = alloc_ctor(1, 2, 0);
        ctor_set(cons, 0, cnstr);
        ctor_set(cons, 1, ctor_get(result, 0));
        ctor_set(result, 0, cons);
        let out = some_choice(result);
        dec(result);
        out
    }
}

fn match_ground<C: Core>(rt: &mut Rt<H<C>>, c: O, p: O, e: O, gen_info: Option<O>, context: &[u64]) -> R<u64> {
    let out = call(rt, 6, &[p as u64, e as u64], context)?;
    if unsafe { tag(out) } != 0 { return Ok(out as u64); }
    let matched = unsafe { unbx(ctor_get(out, 0)) } != 0;
    dec(out);
    if !matched { return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64); }
    match gen_info {
        None => Ok(some_choice(c)),
        Some(info) => call(rt, 7, &[info as u64, c as u64, e as u64], context).map(|out| out as u64),
    }
}

fn after_source<C: Core>(rt: &mut Rt<H<C>>, c: O, a: &[u64]) -> R<u64> {
    let (p, e, context) = (a[1] as O, a[2] as O, &a[3..]);
    if let ExprView::Bvar(v) = unsafe { Ref::from_raw(p).cast::<lean::Expr>() }.view(rt)? {
        let idx = v.de_bruijn_index(rt)?.raw();
        return call(rt, 5, &[c as u64, idx as u64, e as u64], context).map(|out| out as u64);
    }
    let mut owned = Vec::new();
    let out = (|| {
        let ground = call(rt, 1, &[p as u64], &[])?;
        owned.push(ground);
        if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, None, context); }
        let offset = call(rt, 2, &[p as u64], &[])?;
        owned.push(offset);
        if !is_scalar(offset) {
            let pair = unsafe { ctor_get(offset, 0) };
            let (inner, k) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            let nested = call(rt, 2, &[inner as u64], &[])?;
            let invalid = !is_scalar(nested);
            dec(nested);
            if invalid || rt.call_borrowing(rt.host.fns.ematch[0], &[inner as u64])? != 0 { return rt.fallback(a); }
            return Ok(constraint(c, 1, None, inner, Some(k), e));
        }
        let generated = call(rt, 3, &[p as u64], &[])?;
        owned.push(generated);
        if !is_scalar(generated) {
            let pair = unsafe { ctor_get(generated, 0) };
            let (info, p) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            if let ExprView::Bvar(v) = unsafe { Ref::from_raw(p).cast::<lean::Expr>() }.view(rt)? {
                let idx = v.de_bruijn_index(rt)?.raw();
                let assigned = call(rt, 5, &[c as u64, idx as u64, e as u64], context)?;
                if unsafe { tag(assigned) } != 0 || is_scalar(unsafe { ctor_get(assigned, 0) }) { return Ok(assigned as u64); }
                let choice = unsafe { ctor_get(ctor_get(assigned, 0), 0) };
                let out = call(rt, 7, &[info as u64, choice as u64, e as u64], context);
                dec(assigned);
                return out.map(|out| out as u64);
            }
            let ground = call(rt, 1, &[p as u64], &[])?;
            owned.push(ground);
            if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, Some(info), context); }
            let offset = call(rt, 2, &[p as u64], &[])?;
            owned.push(offset);
            if !is_scalar(offset) {
                let pair = unsafe { ctor_get(offset, 0) };
                return Ok(constraint(c, 1, Some(info), unsafe { ctor_get(pair, 0) }, Some(unsafe { ctor_get(pair, 1) }), e));
            }
            return Ok(constraint(c, 0, Some(info), p, None, e));
        }
        Ok(constraint(c, 0, None, p, None, e))
    })();
    for o in owned { dec(o); }
    out
}

/// The arguments of `matchArg?` and `matchArgs?`: the choice, pattern and term (owned), ten borrowed context
/// values and the world.
macro_rules! ematch_args {
    ($c:ident, $p:ident, $e:ident, $x:ident) => {
        [$c.borrow().raw() as u64, $p.borrow().raw() as u64, $e.borrow().raw() as u64, $x[0].raw() as u64, $x[1].raw() as u64, $x[2].raw() as u64, $x[3].raw() as u64,
            $x[4].raw() as u64, $x[5].raw() as u64, $x[6].raw() as u64, $x[7].raw() as u64, $x[8].raw() as u64, $x[9].raw() as u64, bx(0) as u64]
    };
}

lean_rt::prim! {
    fn match_arg[C: Core](rt: H<C>, c: Obj, p: Obj, e: Obj, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj {
        let x = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9];
        owned(match_arg_in(rt, &ematch_args!(c, p, e, x)))
    }
}

lean_rt::prim! {
    fn match_args[C: Core](rt: H<C>, c: Obj, p: Obj, e: Obj, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj {
        let x = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9];
        owned(match_args_in(rt, &ematch_args!(c, p, e, x)))
    }
}

fn match_arg_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if rt.call_borrowing(rt.host.fns.ematch[0], &[a[1]])? != 0 { return Ok(some_choice(a[0] as O)); }
    let saved = call(rt, 4, &[a[0], a[2]], &a[3..])?;
    if unsafe { tag(saved) } != 0 { return Ok(saved as u64); }
    let out = after_source(rt, unsafe { ctor_get(saved, 0) }, a);
    dec(saved);
    out
}

/// Lean matches the last argument first, carrying each choice to the next argument.
fn match_args_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (mut pattern, mut term) = unsafe {
        (Ref::from_raw(a[1] as O).cast::<lean::Expr>(), Ref::from_raw(a[2] as O).cast::<lean::Expr>())
    };
    let mut choice = a[0] as O;
    inc(choice);
    let result = (|| {
        let mut args = a.to_vec();
        while let ExprView::App(p) = pattern.view(rt)? {
            args[0] = choice as u64;
            let ExprView::App(t) = term.view(rt)? else {
                // Lean's app projections supply the diagnostic for a malformed application spine.
                args[1] = pattern.raw() as u64;
                args[2] = term.raw() as u64;
                return rt.fallback(&args);
            };
            args[1] = p.arg(rt)?.raw() as u64;
            args[2] = t.arg(rt)?.raw() as u64;
            let out = rt.call_borrowing(rt.host.fns.ematch[8], &args)? as O;
            if unsafe { tag(out) } != 0 || is_scalar(unsafe { ctor_get(out, 0) }) { return Ok(out as u64); }
            let next = unsafe { ctor_get(ctor_get(out, 0), 0) };
            inc(next); dec(out); dec(choice); choice = next;
            pattern = p.fn_(rt)?;
            term = t.fn_(rt)?;
        }
        Ok(some_choice(choice))
    })();
    dec(choice);
    result
}


pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?", match_arg::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?", match_args::<C>());
}
