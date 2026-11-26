//! Grind's nested-subsingleton traversal, with Lean's pointer map and binder/preprocessing helpers.
use super::*;
use super::super::metam::{MetaArgs, MetaFn, With};
use super::sharing::PointerMap;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, StRef};
use lean_rt::views::ProofOrDecidableResultView;

type Map = PointerMap<lean::Expr>;
pub(super) type MarkArgs<'a> = (Obj<lean::Expr>, Ref<'a, StRef<Map>>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>,
    Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);

pub(super) const VISIT: &str = "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.markNestedSubsingletons";

#[derive(Clone, Copy)]
struct Context<'a> {
    map: Ref<'a, StRef<Map>>,
    methods: Ref<'a>,
    grind_ctx: Ref<'a>,
    grind_state: Ref<'a>,
    sym_ctx: Ref<'a>,
    sym_state: Ref<'a>,
    meta: MetaArgs<'a>,
}

impl<'a> Context<'a> {
    fn with(self, e: Obj<lean::Expr>) -> MarkArgs<'a> {
        (e, self.map, self.methods, self.grind_ctx, self.grind_state, self.sym_ctx, self.sym_state,
            self.meta.ctx, self.meta.state, self.meta.core_ctx, self.meta.core_state, Erased)
    }
}

pub(super) struct Functions {
    marked: Fun<(E<'static>,), bool>,
    classify: MetaFn<(Obj<lean::Expr>,), lean::ProofOrDecidableResult>,
    preprocess: Fun<MarkArgs<'static>, Obj<IoResult<lean::Expr>>>,
    forall: Fun<MarkArgs<'static>, Obj<IoResult<lean::Expr>>>,
    lambda: Fun<MarkArgs<'static>, Obj<IoResult<lean::Expr>>>,
    proof: Fun<(), Obj<lean::Expr>>,
    decidable: Fun<(), Obj<lean::Expr>>,
    empty: Obj<Map>,
}

impl Functions {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let fun = super::super::fun;
        let marked = fun(rt, "Lean.Meta.Grind.isMarkedSubsingletonApp");
        let classify = fun(rt, "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.isProofOrDecidable");
        let [preprocess, forall, lambda, proof, decidable] =
            ["preprocess", "visitForall", "visitLambda", "visit._closed_4", "visit._closed_5"].map(|name| fun(rt, &format!("{VISIT}.{name}")));
        Self {
            marked: rt.typed_fn(marked), classify: rt.typed_fn(classify), preprocess: rt.typed_fn(preprocess),
            forall: rt.typed_fn(forall), lambda: rt.typed_fn(lambda), proof: rt.typed_fn(proof), decidable: rt.typed_fn(decidable),
            empty: sharing::pointer_empty(),
        }
    }
}

fn cache<C: Core>(rt: &mut Rt<H<C>>, cell: Ref<StRef<Map>>, e: E, value: Obj<lean::Expr>) -> R<()> {
    let empty = fns(rt).mark.empty.clone();
    let map = cell.swap(rt, empty)?;
    cell.swap(rt, sharing::pointer_insert(map, e.to_owned(), value))?;
    Ok(())
}

fn traverse<C: Core>(rt: &mut Rt<H<C>>, e: E, ctx: Context<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let marked = fns(rt).mark.marked;
    if rt.call_fn(marked, (e,))? { return Ok(io_ok(e.to_owned())); }
    if let Some(value) = sharing::pointer_find(ctx.map.get(rt), e) {
        return Ok(io_ok(value.to_owned()));
    }
    let classify = fns(rt).mark.classify;
    let result = rt.call_fn(classify, (e.to_owned(),).meta(ctx.meta))?;
    let Some(classified) = result.borrow().ok() else { return Ok(result.rethrow()); };
    let nested = match classified.view() {
        ProofOrDecidableResultView::No => None,
        ProofOrDecidableResultView::Proof(p) => Some((p.type_(), fns(rt).mark.proof)),
        ProofOrDecidableResultView::Decidable(p) => Some((p.p(), fns(rt).mark.decidable)),
    };
    if let Some((ty, constant)) = nested {
        let preprocess = fns(rt).mark.preprocess;
        let preprocessed = rt.call_fn(preprocess, ctx.with(ty.to_owned()))?;
        drop(result);
        let Some(argument) = preprocessed.borrow().ok() else { return Ok(preprocessed); };
        let f = rt.call_fn(constant, ())?;
        let value = apply(rt, f, &[argument, e])?;
        cache(rt, ctx.map, e, value.clone())?;
        return Ok(io_ok(value));
    }
    drop(result);
    let view = e.view(rt)?;
    let value = match view {
        ExprView::App(_) => {
            let (head, children) = spine(rt, e)?;
            let mut values = Vec::with_capacity(children.len());
            let mut changed = false;
            for child in children {
                let result = traverse(rt, child, ctx)?;
                let Some(value) = result.borrow().ok() else { return Ok(result); };
                changed |= !child.same(value);
                values.push(value.to_owned());
            }
            if changed {
                let values: Vec<E> = values.iter().map(Obj::borrow).collect();
                apply(rt, head.to_owned(), &values)?
            } else { e.to_owned() }
        }
        ExprView::Proj(v) => {
            let child = v.struct_(rt)?;
            let result = traverse(rt, child, ctx)?;
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            if value.same(child) { e.to_owned() } else {
                let name = v.type_name(rt)?.to_owned();
                let index = v.idx(rt)?.to_owned();
                mk_proj(rt, name, index, value.to_owned())?
            }
        }
        ExprView::Mdata(v) => {
            let child = v.expr(rt)?;
            let result = traverse(rt, child, ctx)?;
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            if value.same(child) { e.to_owned() } else {
                let data = v.data(rt)?.to_owned();
                mk_mdata(rt, data, value.to_owned())?
            }
        }
        ExprView::ForallE(_) | ExprView::Lam(_) => {
            let f = if matches!(view, ExprView::ForallE(_)) { fns(rt).mark.forall } else { fns(rt).mark.lambda };
            let result = rt.call_fn(f, ctx.with(e.to_owned()))?;
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            value.to_owned()
        }
        _ => return Ok(io_ok(e.to_owned())),
    };
    cache(rt, ctx.map, e, value.clone())?;
    Ok(io_ok(value))
}

lean_rt::prim! {
    fn visit[C: Core](rt: H<C>, e: Obj<lean::Expr>, map: Ref<StRef<Map>>, methods: Ref, grind_ctx: Ref,
        grind_state: Ref, sym_ctx: Ref, sym_state: Ref, mctx: Ref<lean::MetaContext>, ms: Ref<StRef<lean::MetaState>>,
        cctx: Ref<lean::CoreContext>, cs: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<lean::Expr>> {
        traverse(rt, e.borrow(), Context {
            map, methods, grind_ctx, grind_state, sym_ctx, sym_state,
            meta: MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs },
        })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed(&format!("{VISIT}.visit"), visit::<C>());
}
