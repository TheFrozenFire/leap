//! Memoized Meta.transform on the expression cache shared with Lean's binder visitors.
use super::*;
use super::super::fun;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str, StRef};
use lean_rt::views::AssocListView;

const VISIT: &str = "_private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0";

/// The cache `Meta.transform` threads through its visitor: `ExprStructEq` keys (terms, by structural equality and
/// `Expr.data`'s hash) and their results, in a cell.
type Cache = StRef<lean::HashMapRaw<lean::Expr, lean::Expr>>;

/// The visitor's arguments, as Lean's code passes them: the pre- and post-steps, its three flags, the term, the cache,
/// and the Meta and Core contexts and states.
type VisitArgs<'a> = (Obj, Obj, u8, u8, u8, Obj<lean::Expr>, Ref<'a, Cache>, Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);

/// The visitor's Lean helpers: its component name, its body (the cache miss: the steps, binders and children) and
/// its cache insertion.
pub(super) struct Visit {
    component: Fun<(), Obj<Str>>,
    body: Fun<(Obj<Str>, Obj, Obj<lean::Expr>, Obj, u8, u8, u8, Ref<'static, Cache>, Ref<'static, lean::MetaContext>, Ref<'static, StRef<lean::MetaState>>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>>,
    save: Fun<(Ref<'static, Cache>, Obj<lean::Expr>, Obj<lean::Expr>, Erased), Obj>,
}

impl Visit {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Visit {
        let [component, body, save] = ["_closed_0", "_lam_1", "_lam_2"].map(|suffix| fun(rt, &format!("{VISIT}.{suffix}")));
        Visit { component: rt.typed_fn(component), body: rt.typed_fn(body), save: rt.typed_fn(save) }
    }
}

/// The value `cache` (a `Raw₀` keyed by `ExprStructEq`) has for `e`, borrowed from the cache.
fn cached<'a, C: Core>(rt: &mut Rt<H<C>>, cache: Ref<'a, lean::HashMapRaw<lean::Expr, lean::Expr>>, e: E) -> R<Option<E<'a>>> {
    let hash = expr_data(rt, e)? as u32;
    let buckets = cache.buckets();
    // ExprStructEq uses Expr.data.hash; Raw₀ folds its upper sixteen bits into the bucket index.
    let i = ((hash ^ (hash >> 16)) as usize) & (buckets.len() - 1);
    let mut bucket = buckets.get(i).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = bucket.view() {
        let key = c.key();
        if e.same(key) || super::queries::expr_eq(rt, e, key, true)? {
            return Ok(Some(c.value()));
        }
        bucket = c.tail();
    }
    Ok(None)
}

lean_rt::prim! {
    fn visit[C: Core](rt: H<C>, pre: Obj, post: Obj, f1: u8, f2: u8, f3: u8, e: Obj<lean::Expr>, cache: Ref<Cache>, mctx: Ref<lean::MetaContext>, ms: Ref<StRef<lean::MetaState>>, cctx: Ref<lean::CoreContext>, cs: Ref<StRef<lean::CoreState>>, w: Erased) -> Obj<IoResult<lean::Expr>> {
        let table = cache.get(rt).to_owned();
        if let Some(value) = cached(rt, table.borrow(), e.borrow())? {
            return Ok(io_ok(value.to_owned()));
        }
        drop(table);
        let (depth, max_depth) = (cctx.curr_rec_depth(), cctx.to_cold().max_rec_depth());
        let args: VisitArgs = (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w);
        let (Some(d), Some(max)) = (depth.small(), max_depth.small()) else { return rt.fallback_fn(args) };
        if d == usize::MAX / 2 || (max != 0 && d == max) { return rt.fallback_fn(args) }
        let (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w) = args;
        // The context one level deeper.
        let next = Obj::<lean::CoreContext>::new(cctx.to_cold().to_owned(), Obj::small(d + 1), cctx.ref_().to_owned(), cctx.diag(), cctx.suppress_elab_errors());
        let v = &fns(rt).transform_visit;
        let (component, body, save) = (v.component, v.body, v.save);
        let component = rt.call_fn(component, ())?;
        // The body checks cancellation and heartbeats, calls the supplied pre- and post-steps,
        // opens binders in MetaM, and reenters this visitor with the same cache reference.
        let io = rt.call_fn(body, (component, pre, e.clone(), post, f1, f2, f3, cache, mctx, ms, next.borrow(), cs, w))?;
        if let Some(value) = io.borrow().ok() {
            rt.call_fn(save, (cache, e, value.to_owned(), Erased))?;
        }
        Ok(io)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed(VISIT, visit::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super as layer;
    use layer::frame::Owned;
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
            m.rt.host.set_test_elab(&mut elab);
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
            let terms: Vec<_> = (0..256).map(|i| Owned(mk_bvar(rt, (i * 23) % 79).unwrap().into_raw())).collect();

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
