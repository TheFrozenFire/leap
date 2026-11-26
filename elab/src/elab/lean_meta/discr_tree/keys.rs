//! Discrimination-tree key construction after Lean's root-sensitive reduction.
use super::super::metam::{MetaArgs, MetaFn, With};
use super::*;
use lean_rt::typed::Fun;
use lean_rt::view::{Array, Bool, IoResult, Opt, Prod};

type KeyResult = Prod<lean::DiscrKey, Array<lean::Expr>>;

fn result(key: Obj<lean::DiscrKey>, args: Vec<Obj<lean::Expr>>) -> Obj<IoResult<KeyResult>> {
    Obj::<IoResult<KeyResult>>::ok(Obj::pair(key, Obj::array_of(args.into_iter())))
}

fn stuck<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<IoResult<KeyResult>>> {
    let f: Fun<(Obj,), Obj> = rt.typed_fn(rt.host.fns.mk_stuck_exception);
    Ok(Obj::<IoResult<KeyResult>>::error(
        rt.call_fn(f, (Obj::scalar(0),))?,
    ))
}

lean_rt::prim! {
    /// `getKeyArgs (e) (isMatch) (root)` in `MetaM`.
    pub(super) fn key_args[C: Core](rt: H<C>, e: Obj<lean::Expr>, is_match: u8, root: u8,
        ctx: Ref<lean::MetaContext>, state: Ref<lean_rt::view::StRef<lean::MetaState>>,
        core_ctx: Ref<lean::CoreContext>, core_state: Ref<lean_rt::view::StRef<lean::CoreState>>, _w: Erased
    ) -> Obj<IoResult<KeyResult>> {
        key_args_in(rt, e, is_match != 0, root != 0, MetaArgs { ctx, state, core_ctx, core_state })
    }
}

pub(super) fn key_args_in<C: Core>(
    rt: &mut Rt<H<C>>,
    e: Obj<lean::Expr>,
    is_match: bool,
    root: bool,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<KeyResult>>> {
    let [reduce, numeral, matcher, recursor, read_only] = rt.host.fns.discr_keys;
    let reduce: MetaFn<(Obj<lean::Expr>, u8), lean::Expr> = rt.typed_fn(reduce);
    let reduced = rt.call_fn(reduce, (e, root as u8).meta(m))?;
    let Some(e) = reduced.borrow().ok() else {
        return Ok(reduced.rethrow());
    };
    if !root {
        let numeral: Fun<(Obj<lean::Expr>,), Obj<Opt<lean::Literal>>> = rt.typed_fn(numeral);
        let literal = rt.call_fn(numeral, (e.to_owned(),))?;
        if let Some(lit) = literal.borrow().get() {
            return Ok(result(Obj::lit(lit.to_owned()), Vec::new()));
        }
    }
    let mut head = e;
    let mut args = Vec::new();
    while let ExprView::App(app) = head.view(rt)? {
        args.push(app.arg(rt)?.to_owned());
        head = app.fn_(rt)?;
    }
    let key = match head.view(rt)? {
        ExprView::Lit(lit) => Obj::lit(lit.field0(rt)?.to_owned()),
        ExprView::Const(constant) => {
            let name = constant.decl_name(rt)?;
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex()
                && (super::super::handles::expr_flags(rt, e.erase())? >> 41) & 1 != 0
            {
                let env = m.core_state.get(rt).env().to_owned();
                let reducible: Fun<(Ref<lean_rt::obj::Any>, Ref<lean::Name>), u8> =
                    rt.typed_fn(rt.host.fns.unfold_queries[0]);
                if rt.call_fn(reducible, (env.borrow(), name))? == 0 {
                    return stuck(rt);
                }
                let matcher: Fun<
                    (Ref<lean_rt::obj::Any>, Ref<lean::Expr>),
                    Obj<Opt<lean::MatcherInfo>>,
                > = rt.typed_fn(matcher);
                let info = rt.call_fn(matcher, (env.borrow(), e))?;
                if let Some(info) = info.borrow().get() {
                    let start = info
                        .num_params()
                        .small()
                        .and_then(|n| n.checked_add(1))
                        .unwrap_or(usize::MAX);
                    let end = info
                        .num_discrs()
                        .small()
                        .and_then(|n| start.checked_add(n))
                        .unwrap_or(usize::MAX);
                    let len = args.len();
                    for i in start.min(len)..end.min(len) {
                        let arg = &args[len - 1 - i];
                        if (super::super::handles::expr_flags(rt, arg.borrow().erase())? >> 41) & 1
                            != 0
                        {
                            return stuck(rt);
                        }
                    }
                } else {
                    let recursor: Fun<(Ref<lean_rt::obj::Any>, Ref<lean::Name>), u8> =
                        rt.typed_fn(recursor);
                    if rt.call_fn(recursor, (env.borrow(), name))? != 0 {
                        return stuck(rt);
                    }
                }
            }
            Obj::const_(name.to_owned(), Obj::small(args.len()))
        }
        ExprView::Fvar(v) => Obj::fvar(v.fvar_id(rt)?.to_owned(), Obj::small(args.len())),
        ExprView::Mvar(v) => {
            if is_match {
                return Ok(result(Obj::other(), Vec::new()));
            }
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex() {
                return Ok(result(Obj::star(), Vec::new()));
            }
            let read_only: MetaFn<(Obj<lean::MVarId>,), Bool> = rt.typed_fn(read_only);
            let mvar_id = v.mvar_id(rt)?.to_owned();
            let answer = rt.call_fn(read_only, (mvar_id,).meta(m))?;
            let Some(value) = answer.borrow().ok() else {
                return Ok(answer.rethrow());
            };
            return Ok(result(
                if value.get() {
                    Obj::other()
                } else {
                    Obj::star()
                },
                Vec::new(),
            ));
        }
        ExprView::Proj(proj) => {
            args.insert(0, proj.struct_(rt)?.to_owned());
            Obj::proj(
                proj.type_name(rt)?.to_owned(),
                proj.idx(rt)?.to_owned(),
                Obj::small(args.len() - 1),
            )
        }
        ExprView::ForallE(binder) => {
            return Ok(result(
                Obj::arrow(),
                vec![binder.binder_type(rt)?.to_owned()],
            ));
        }
        _ => return Ok(result(Obj::other(), Vec::new())),
    };
    Ok(result(key, args))
}
