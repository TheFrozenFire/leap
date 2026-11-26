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
    use super::super::testing::lean;
    use lean_rt::interp::{Kind, Own};
    use lean_rt::view::Opt;

    thread_local! {
        /// The terms the cache-miss body ran on, with the recursion depth it saw.
        static STEPS: std::cell::RefCell<Vec<(usize, usize)>> = Default::default();
    }

    lean_rt::prim! {
        /// The visitor's body, reduced to recording its term and depth: the term itself, or as an exception with the
        /// first flag.
        fn body[C: Core](_rt: H<C>, _component: Obj<Str>, _pre: Obj, e: Obj<lean::Expr>, _post: Obj, f1: u8, _f2: u8, _f3: u8, _cache: Ref<Cache>, _mctx: Ref<lean::MetaContext>, _ms: Ref<StRef<lean::MetaState>>, cctx: Ref<lean::CoreContext>, _cs: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<lean::Expr>> {
            STEPS.with_borrow_mut(|log| log.push((e.borrow().addr(), cctx.curr_rec_depth().unbox())));
            Ok(if f1 == 1 { Obj::error(e.erase()) } else { Obj::ok(e) })
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn meta_transform_cache_matches_ir_on_shared_terms_and_exceptions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut m = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            m.rt.host.set_test_elab(&mut elab);
            let rt = &mut m.rt;
            let visitor: Fun<VisitArgs<'static>, Obj<IoResult<lean::Expr>>> = { let f = fun(rt, VISIT); rt.typed_fn(f) };
            let miss = fns(rt).transform_visit.body.id() as usize;
            rt.fns[miss].kind = Kind::Prim(body::<Native>().imp, Own::Typed(body::<Native>().sig));
            rt.fns[miss].host = true;
            let initial = Obj::<lean::HashMapRaw<lean::Expr, lean::Expr>>::new(Obj::small(0), Obj::array_of((0..16).map(|_| Obj::<lean::AssocList<lean::Expr, lean::Expr>>::nil())));
            let anonymous = Obj::<lean::Name>::anonymous_impl;
            let traces = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(Obj::small(0), Obj::array_of(std::iter::once(Obj::<lean::AssocList<lean::Name, Any>>::nil())));
            let cold = Obj::<lean::CoreColdContext>::new(Obj::<Str>::string_of(""), Obj::scalar(0), Obj::scalar(0), Obj::small(64), anonymous(), Obj::list_of(std::iter::empty()),
                Obj::small(0), Obj::small(0), anonymous(), Obj::small(0), Obj::<Opt<Any>>::none(), traces);
            let ctx = Obj::<lean::CoreContext>::new(cold, Obj::small(7), Obj::scalar(0), false, false);
            let (mctx, ms, cs) = (Ref::scalar(0), Ref::scalar(0), Ref::scalar(0));
            let terms: Vec<_> = (0..256).map(|i| mk_bvar(rt, (i * 23) % 79).unwrap()).collect();
            let mut results = Vec::new();
            for native in [false, true] {
                let cache = rt.new_ref(initial.clone());
                let mut answers = Vec::new();
                for (i, term) in terms.iter().enumerate() {
                    let args: VisitArgs = (Obj::scalar(0), Obj::scalar(0), u8::from(i % 5 == 0), 0, 0, term.clone(), cache.borrow(),
                        unsafe { mctx.cast() }, unsafe { ms.cast() }, ctx.borrow(), unsafe { cs.cast() }, Erased);
                    let out = if native { rt.call_fn(visitor, args) } else { lean(rt, visitor, &[], args) }.unwrap();
                    answers.push((out.borrow().tag(), out.borrow().erase().field(0).addr()));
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
