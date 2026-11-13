//! Grind's nested-subsingleton traversal, with Lean's pointer map and binder/preprocessing helpers.
use super::*;
use lean_rt::interp::Own;

fn ok(e: O) -> u64 { lean_rt::prims::sys::io_ok(e) as u64 }

fn cache(ref_: O, e: O, value: O) {
    unsafe {
        let map = *cell_val(ref_);
        *cell_val(ref_) = bx(0);
        inc(e); inc(value);
        *cell_val(ref_) = sharing::pointer_insert(map, e, value);
    }
}

pub(super) fn visit<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = a[0] as O;
    let fs = rt.host.fns.grind_mark;
    if rt.call_borrowing(fs[0], &[e as u64])? != 0 { inc(e); return Ok(ok(e)); }
    if let Some(value) = unsafe { sharing::pointer_find(*cell_val(a[1] as O), e) } {
        inc(value); return Ok(ok(value));
    }
    let mut args = [0; 12];
    args.copy_from_slice(a);
    let mut classify_args = [0; 6];
    classify_args[0] = e as u64;
    classify_args[1..].copy_from_slice(&a[7..]);
    let classified = rt.call_borrowing(fs[1], &classify_args)? as O;
    if unsafe { tag(classified) } != 0 { return Ok(classified as u64); }
    let classification = unsafe { ctor_get(classified, 0) };
    let kind = obj_tag(classification);
    if kind != 0 {
        args[0] = unsafe { ctor_get(classification, 0) } as u64;
        let preprocessed = rt.call_borrowing(fs[2], &args);
        dec(classified);
        let preprocessed = preprocessed? as O;
        if unsafe { tag(preprocessed) } != 0 { return Ok(preprocessed as u64); }
        let constant = rt.call_borrowing(fs[if kind == 1 { 5 } else { 6 }], &[]);
        let result = (|| {
            let constant = constant? as O;
            let argument = unsafe { ctor_get(preprocessed, 0) };
            let f = apply(rt, constant, &[argument, e])?;
            cache(a[1] as O, e, f);
            Ok(ok(f))
        })();
        dec(preprocessed);
        return result;
    }
    dec(classified);
    let t = tag_of(rt, e)?;
    let value = match t {
        APP => {
            let mut head = e;
            let mut children = Vec::new();
            while tag_of(rt, head)? == APP {
                children.push(field(rt, head, 1)?);
                head = field(rt, head, 0)?;
            }
            let mut values = Vec::with_capacity(children.len());
            let mut changed = false;
            for &child in children.iter().rev() {
                args[0] = child as u64;
                let result = visit(rt, &args);
                let result = match result {
                    Ok(result) => result as O,
                    Err(error) => { for value in values { dec(value); } return Err(error); }
                };
                if unsafe { tag(result) } != 0 {
                    for value in values { dec(value); }
                    return Ok(result as u64);
                }
                let value = unsafe { ctor_get(result, 0) };
                inc(value); dec(result);
                changed |= child != value;
                values.push(value);
            }
            let result = if changed { inc(head); apply(rt, head, &values) } else { inc(e); Ok(e) };
            for value in values { dec(value); }
            result?
        }
        PROJ | MDATA => {
            let index = if t == PROJ { 2 } else { 1 };
            let child = field(rt, e, index)?;
            args[0] = child as u64;
            let result = visit(rt, &args)? as O;
            if unsafe { tag(result) } != 0 { return Ok(result as u64); }
            let value = unsafe { ctor_get(result, 0) };
            let rebuilt = if value == child { inc(e); Ok(e) } else {
                let mut fields = [0; 3];
                for (i, slot) in fields[..index].iter_mut().enumerate() {
                    let field = field(rt, e, i)?;
                    inc(field); *slot = field as u64;
                }
                inc(value); fields[index] = value as u64;
                build(rt, t, &fields[..index + 1])
            };
            dec(result);
            rebuilt?
        }
        FORALL | LAM => {
            let result = rt.call_borrowing(fs[if t == FORALL { 3 } else { 4 }], a)? as O;
            if unsafe { tag(result) } != 0 { return Ok(result as u64); }
            let value = unsafe { ctor_get(result, 0) };
            inc(value); dec(result);
            value
        }
        _ => { inc(e); return Ok(ok(e)); }
    };
    cache(a[1] as O, e, value);
    Ok(ok(value))
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.markNestedSubsingletons.visit", visit, Own::Borrow);
}
