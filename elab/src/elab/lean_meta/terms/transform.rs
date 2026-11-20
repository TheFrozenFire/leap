//! Memoized Meta.transform on the expression cache shared with Lean's binder visitors.
use super::*;
use super::super::{boundary, frame::Owned, fun};
use lean_rt::interp::Own;

const VISIT: &str = "_private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0";

pub(in super::super) fn callbacks<C: Core>(rt: &mut Rt<H<C>>) -> [u32; 3] {
    ["_closed_0", "_lam_1", "_lam_2"].map(|suffix| fun(rt, &format!("{VISIT}.{suffix}")))
}

fn cached<C: Core>(rt: &mut Rt<H<C>>, cache: O, e: O) -> R<Option<O>> {
    let hash = expr_data(rt, unsafe { Ref::from_raw(e) })? as u32;
    unsafe {
        let buckets = ctor_get(cache, 1);
        // ExprStructEq uses Expr.data.hash; Raw₀ folds its upper sixteen bits into the bucket index.
        let i = ((hash ^ (hash >> 16)) as usize) & (array_size(buckets) - 1);
        let mut bucket = array_get(buckets, i);
        while !is_scalar(bucket) {
            let key = ctor_get(bucket, 0);
            if e == key || boundary::eq_go(rt, &[e as u64, key as u64], true)? != 0 {
                return Ok(Some(ctor_get(bucket, 1)));
            }
            bucket = ctor_get(bucket, 2);
        }
        Ok(None)
    }
}

fn visit<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (expr, cache, context) = (a[5] as O, a[6] as O, a[9] as O);
    if let Some(value) = cached(rt, unsafe { *cell_val(cache) }, expr)? {
        inc(value);
        return Ok(lean_rt::prims::sys::io_ok(value) as u64);
    }

    let depth = unsafe { ctor_get(context, 1) };
    let max_depth = unsafe { ctor_get(ctor_get(context, 0), 3) };
    if !is_scalar(depth) || !is_scalar(max_depth) || unbx(depth) == usize::MAX / 2
        || (max_depth != bx(0) && depth == max_depth) {
        return rt.fallback(a);
    }

    let next_context = Owned(unsafe { copy_ctor(context) });
    unsafe { ctor_set(next_context.0, 1, bx(unbx(depth) + 1)); }
    let [component, body, save] = rt.host.fns.transform_visit;
    let component = Owned(rt.call(component, &[])? as O);
    // The body checks cancellation and heartbeats, calls the supplied pre- and post-steps,
    // opens binders in MetaM, and reenters this visitor with the same cache reference.
    let io = Owned(rt.call_borrowing(body, &[
        component.0 as u64, a[0], a[5], a[1], a[2], a[3], a[4],
        a[6], a[7], a[8], next_context.0 as u64, a[10], a[11],
    ])? as O);
    if unsafe { tag(io.0) } == 0 {
        let value = unsafe { ctor_get(io.0, 0) };
        rt.call_borrowing(save, &[a[6], a[5], value as u64, a[11]])?;
    }
    inc(io.0);
    Ok(io.0 as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over(VISIT, visit, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super as layer;
    use lean_rt::interp::Kind;

    thread_local! {
        static STEPS: std::cell::RefCell<Vec<(O, usize)>> = Default::default();
    }

    fn body<C: Core>(_: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
        unsafe {
            let e = args[2] as O;
            let depth = unbx(ctor_get(args[10] as O, 1));
            STEPS.with_borrow_mut(|log| log.push((e, depth)));
            let result = alloc_ctor(u8::from(args[4] == 1), 1, 0);
            inc(e);
            ctor_set(result, 0, e);
            Ok(result as u64)
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn meta_transform_cache_matches_ir_on_shared_terms_and_exceptions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut m = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            m.rt.host.elab = &mut elab;
            let rt = &mut m.rt;
            let visitor = fun(rt, VISIT);
            let miss = rt.host.fns.transform_visit[1] as usize;
            rt.fns[miss].kind = Kind::Prim(body::<Native>, Own::Borrow);
            rt.fns[miss].host = true;
            let initial = Owned(alloc_ctor(0, 2, 0));
            ctor_set(initial.0, 0, bx(0));
            ctor_set(initial.0, 1, lean_rt::prims::array::mk_array(&[bx(0); 16]));
            let cold = alloc_ctor(0, 4, 0);
            for i in 0..4 { ctor_set(cold, i, bx(0)); }
            ctor_set(cold, 3, bx(64));
            let ctx = Owned(alloc_ctor(0, 3, 2));
            ctor_set(ctx.0, 0, cold);
            ctor_set(ctx.0, 1, bx(7));
            ctor_set(ctx.0, 2, bx(0));
            let terms: Vec<_> = (0..256).map(|i| Owned(mk_bvar(rt, (i * 23) % 79).unwrap())).collect();

            let mut results = Vec::new();
            for native in [false, true] {
                rt.fns[visitor as usize].kind = if native { Kind::Prim(visit, Own::Borrow) } else { Kind::Ir };
                rt.fns[visitor as usize].host = native;
                inc(initial.0);
                let cache = Owned(alloc_cell(REF, initial.0, bx(0)));
                set_cell_context(cache.0, <H<Native> as Host>::cell_context(rt));
                let mut answers = Vec::new();
                for (i, term) in terms.iter().enumerate() {
                    let args = [bx(0) as u64, bx(0) as u64, u64::from(i % 5 == 0), 0, 0,
                        term.0 as u64, cache.0 as u64, bx(0) as u64, bx(0) as u64, ctx.0 as u64, bx(0) as u64, 0];
                    let out = Owned(rt.call_borrowing(visitor, &args).unwrap() as O);
                    answers.push((tag(out.0), ctor_get(out.0, 0)));
                }
                let steps = STEPS.with_borrow_mut(std::mem::take);
                assert!(steps.iter().all(|&(_, depth)| depth == 8));
                assert!(steps.len() < terms.len());
                results.push((answers, steps));
            }
            assert_eq!(results[0], results[1]);
        }).unwrap().join().unwrap();
    }
}
