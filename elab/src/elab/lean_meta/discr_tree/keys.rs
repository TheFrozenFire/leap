//! Discrimination-tree key construction after Lean's root-sensitive reduction.
use super::super::metam::{MetaArgs, With};
use super::*;
use lean_rt::typed::Fun;
use lean_rt::view::{Array, IoResult};

type KeyResult = Prod<lean::DiscrKey, Array<lean::Expr>>;

fn result(key: Obj<lean::DiscrKey>, args: Vec<Ref<'_, lean::Expr>>) -> Obj<IoResult<KeyResult>> {
    Obj::<IoResult<KeyResult>>::ok(Obj::pair(key, Obj::array_of(args.into_iter().map(Ref::to_owned))))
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
    let Functions {
        reduce,
        numeral,
        matcher,
        recursor,
        read_only,
        ..
    } = super::fns(rt);
    let reduced = rt.call_fn(reduce, (e, root as u8).meta(m))?;
    let Some(e) = reduced.borrow().ok() else {
        return Ok(reduced.rethrow());
    };
    if !root {
        let literal = rt.call_fn(numeral, (e.to_owned(),))?;
        if let Some(lit) = literal.borrow().get() {
            return Ok(result(Obj::<lean::DiscrKey>::lit(lit.to_owned()), Vec::new()));
        }
    }
    let mut head = e;
    let mut args = Vec::new();
    while let ExprView::App(app) = head.view(rt)? {
        args.push(app.arg(rt)?);
        head = app.fn_(rt)?;
    }
    let key = match head.view(rt)? {
        ExprView::Lit(lit) => Obj::<lean::DiscrKey>::lit(lit.field0(rt)?.to_owned()),
        ExprView::Const(constant) => {
            let name = constant.decl_name(rt)?;
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex()
                && (super::super::handles::expr_flags(rt, e.erase())? >> 41) & 1 != 0
            {
                let env = m.core_state.get(rt).env().to_owned();
                // `getReducibilityStatusCore (env) (declName)` takes both owned.
                let reducible: Fun<(Obj<lean_rt::obj::Any>, Obj<lean::Name>), u8> =
                    rt.typed_fn(rt.host.fns.unfold_queries[0]);
                if rt.call_fn(reducible, (env.clone(), name.to_owned()))? == 0 {
                    return stuck(rt);
                }
                let info = rt.call_fn(matcher, (env.clone(), e))?;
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
                        let arg = args[len - 1 - i];
                        if (super::super::handles::expr_flags(rt, arg.erase())? >> 41) & 1
                            != 0
                        {
                            return stuck(rt);
                        }
                    }
                } else {
                    if rt.call_fn(recursor, (env.clone(), name.to_owned()))? != 0 {
                        return stuck(rt);
                    }
                }
            }
            Obj::<lean::DiscrKey>::const_(name.to_owned(), Obj::small(args.len()))
        }
        ExprView::Fvar(v) => Obj::<lean::DiscrKey>::fvar(v.fvar_id(rt)?.to_owned(), Obj::small(args.len())),
        ExprView::Mvar(v) => {
            if is_match {
                return Ok(result(Obj::<lean::DiscrKey>::other(), Vec::new()));
            }
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex() {
                return Ok(result(Obj::star(), Vec::new()));
            }
            let mvar_id = v.mvar_id(rt)?.to_owned();
            let answer = rt.call_fn(read_only, (mvar_id,).meta(m))?;
            let Some(value) = answer.borrow().ok() else {
                return Ok(answer.rethrow());
            };
            return Ok(result(
                if value.get() {
                    Obj::<lean::DiscrKey>::other()
                } else {
                    Obj::star()
                },
                Vec::new(),
            ));
        }
        ExprView::Proj(proj) => {
            args.insert(0, proj.struct_(rt)?);
            Obj::<lean::DiscrKey>::proj(
                proj.type_name(rt)?.to_owned(),
                proj.idx(rt)?.to_owned(),
                Obj::small(args.len() - 1),
            )
        }
        ExprView::ForallE(binder) => {
            return Ok(result(
                Obj::arrow(),
                vec![binder.binder_type(rt)?],
            ));
        }
        _ => return Ok(result(Obj::<lean::DiscrKey>::other(), Vec::new())),
    };
    Ok(result(key, args))
}
