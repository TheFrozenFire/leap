//! Lean core E-matching argument dispatch.
use super::*;
use lean_rt::typed::{Arg, Args, Fun, Param};
use lean_rt::view::{Array, Bool, Nat, Prod};

/// The ten borrowed GoalM context and state arguments after an E-matching function's own arguments.
#[derive(Clone, Copy)]
struct GoalArgs<'a> {
    values: [Ref<'a>; 10],
}

trait WithGoal<'a>: Sized {
    type Args: Args;
    fn goal(self, context: GoalArgs<'a>) -> Self::Args;
}

macro_rules! with_goal {
    ($($a:ident),*) => {
        impl<'a, $($a: Arg),*> WithGoal<'a> for ($($a,)*) {
            type Args = ($($a,)* Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Ref<'a>, Erased);
            #[allow(non_snake_case)]
            fn goal(self, context: GoalArgs<'a>) -> Self::Args {
                let ($($a,)*) = self;
                let [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] = context.values;
                ($($a,)* x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, Erased)
            }
        }
    };
}
with_goal!(A0, A1);
with_goal!(A0, A1, A2);

type GoalFn<A, T> = Fun<<A as WithGoal<'static>>::Args, Obj<IoResult<T>>>;

/// Lean E-matching helpers, validated once when the meta image is loaded.
#[derive(Clone, Copy)]
pub(in crate::elab::lean_meta) struct Functions {
    dontcare: Fun<(Ref<'static, lean::Expr>,), bool>,
    ground: Fun<(Ref<'static, lean::Expr>,), Obj<Opt<lean::Expr>>>,
    offset: Fun<(Obj<lean::Expr>,), Obj<Opt<Prod<lean::Expr, Nat>>>>,
    generated: Fun<(Obj<lean::Expr>,), Obj<Opt<Prod<Any, lean::Expr>>>>,
    save_source: GoalFn<(Obj<lean::GrindEMatchChoice>, Ref<'static, lean::Expr>), lean::GrindEMatchChoice>,
    assign: GoalFn<
        (Obj<lean::GrindEMatchChoice>, Ref<'static, Nat>, Obj<lean::Expr>),
        Opt<lean::GrindEMatchChoice>,
    >,
    match_ground: GoalFn<(Obj<lean::Expr>, Obj<lean::Expr>), Bool>,
    assign_generated: GoalFn<
        (Ref<'static, Any>, Obj<lean::GrindEMatchChoice>, Obj<lean::Expr>),
        Opt<lean::GrindEMatchChoice>,
    >,
    match_arg: GoalFn<
        (
            Obj<lean::GrindEMatchChoice>,
            Obj<lean::Expr>,
            Obj<lean::Expr>,
        ),
        Opt<lean::GrindEMatchChoice>,
    >,
}

impl Functions {
    pub(in crate::elab::lean_meta) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        fn typed<C: Core, A: Args, T: Param>(rt: &mut Rt<H<C>>, name: &str) -> Fun<A, T> {
            let f = super::super::fun(rt, name);
            rt.typed_fn(f)
        }
        Self {
            dontcare: typed(rt, "Lean.Meta.Grind.isPatternDontCare"),
            ground: typed(rt, "Lean.Meta.Grind.groundPattern?"),
            offset: typed(rt, "Lean.Meta.Grind.isOffsetPattern?"),
            generated: typed(rt, "Lean.Meta.Grind.isGenPattern?"),
            save_source: typed(
                rt,
                "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.saveSource",
            ),
            assign: typed(
                rt,
                "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.assign?",
            ),
            match_ground: typed(
                rt,
                "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchGroundPattern",
            ),
            assign_generated: typed(rt, "Lean.Meta.Grind.GenPatternInfo.assign?"),
            match_arg: typed(
                rt,
                "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?",
            ),
        }
    }
}

fn fns<C: Core>(rt: &Rt<H<C>>) -> Functions {
    rt.host.fns.ematch.expect("E-matching helpers are initialized")
}

type Choice = lean::GrindEMatchChoice;
type ResultChoice = IoResult<Opt<Choice>>;

fn some_choice(c: Obj<Choice>) -> Obj<ResultChoice> {
    Obj::<IoResult<Opt<Choice>>>::ok(Obj::<Opt<Choice>>::some(c))
}

fn constraint(
    c: Ref<Choice>,
    gen_info: Option<Ref<Any>>,
    p: Ref<lean::Expr>,
    k: Option<Ref<Nat>>,
    e: Ref<lean::Expr>,
) -> Obj<ResultChoice> {
    let gen_info = match gen_info {
        Some(info) => Obj::<Opt<Any>>::some(info.to_owned()),
        None => Obj::none(),
    };
    let cnstr = match k {
        Some(k) => Obj::<lean::GrindEMatchCnstr>::offset(
            gen_info,
            p.to_owned(),
            k.to_owned(),
            e.to_owned(),
        ),
        None => Obj::<lean::GrindEMatchCnstr>::match_(gen_info, p.to_owned(), e.to_owned()),
    };
    let mut choice = c.copy_ctor().into_mut();
    let prior = choice.get().cnstrs().to_owned();
    choice.set_cnstrs(Obj::<List<lean::GrindEMatchCnstr>>::cons(cnstr, prior));
    some_choice(choice.into_obj())
}

fn match_ground<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Ref<Choice>,
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    gen_info: Option<Ref<Any>>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let fs = fns(rt);
    let out = rt.call_fn(fs.match_ground, (p.to_owned(), e.to_owned()).goal(context))?;
    let Some(matched) = out.borrow().ok() else {
        return Ok(out.rethrow());
    };
    if !matched.get() {
        return Ok(Obj::<IoResult<Opt<Choice>>>::ok(Obj::none()));
    }
    match gen_info {
        None => Ok(some_choice(c.to_owned())),
        Some(info) => rt.call_fn(
            fs.assign_generated,
            (info, c.to_owned(), e.to_owned()).goal(context),
        ),
    }
}

fn after_source<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Ref<Choice>,
    original: (&Obj<Choice>, &Obj<lean::Expr>, &Obj<lean::Expr>),
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let fs = fns(rt);
    if let ExprView::Bvar(v) = p.view(rt)? {
        let idx = v.de_bruijn_index(rt)?;
        return rt.call_fn(
            fs.assign,
            (c.to_owned(), idx, e.to_owned()).goal(context),
        );
    }
    let ground = rt.call_fn(fs.ground, (p,))?;
    if let Some(inner) = ground.borrow().get() {
        return match_ground(rt, c, inner, e, None, context);
    }
    let offset = rt.call_fn(fs.offset, (p.to_owned(),))?;
    if let Some(pair) = offset.borrow().get() {
        let (inner, k) = (pair.fst(), pair.snd());
        let nested = rt.call_fn(fs.offset, (inner.to_owned(),))?;
        let invalid = nested.borrow().get().is_some();
        if invalid || rt.call_fn(fs.dontcare, (inner,))? {
            return rt.fallback_fn(
                (original.0.clone(), original.1.clone(), original.2.clone()).goal(context),
            );
        }
        return Ok(constraint(c, None, inner, Some(k), e));
    }
    let generated = rt.call_fn(fs.generated, (p.to_owned(),))?;
    if let Some(pair) = generated.borrow().get() {
        let (info, p) = (pair.fst(), pair.snd());
        if let ExprView::Bvar(v) = p.view(rt)? {
            let idx = v.de_bruijn_index(rt)?;
            let assigned = rt.call_fn(
                fs.assign,
                (c.to_owned(), idx, e.to_owned()).goal(context),
            )?;
            let Some(choice) = assigned.borrow().ok().and_then(|opt| opt.get()) else {
                return Ok(assigned);
            };
            return rt.call_fn(
                fs.assign_generated,
                (info, choice.to_owned(), e.to_owned()).goal(context),
            );
        }
        let ground = rt.call_fn(fs.ground, (p,))?;
        if let Some(inner) = ground.borrow().get() {
            return match_ground(rt, c, inner, e, Some(info), context);
        }
        let offset = rt.call_fn(fs.offset, (p.to_owned(),))?;
        if let Some(pair) = offset.borrow().get() {
            return Ok(constraint(c, Some(info), pair.fst(), Some(pair.snd()), e));
        }
        return Ok(constraint(c, Some(info), p, None, e));
    }
    Ok(constraint(c, None, p, None, e))
}

lean_rt::prim! {
    fn match_arg[C: Core](rt: H<C>, c: Obj<Choice>, p: Obj<lean::Expr>, e: Obj<lean::Expr>, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj<ResultChoice> {
        match_arg_in(rt, c, p, e, GoalArgs { values: [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] })
    }
}

fn match_arg_in<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    p: Obj<lean::Expr>,
    e: Obj<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let fs = fns(rt);
    if rt.call_fn(fs.dontcare, (p.borrow(),))? {
        return Ok(some_choice(c));
    }
    let saved = rt.call_fn(fs.save_source, (c.clone(), e.borrow()).goal(context))?;
    let Some(choice) = saved.borrow().ok() else {
        return Ok(saved.rethrow());
    };
    after_source(rt, choice, (&c, &p, &e), p.borrow(), e.borrow(), context)
}

lean_rt::prim! {
    fn match_args[C: Core](rt: H<C>, c: Obj<Choice>, p: Obj<lean::Expr>, e: Obj<lean::Expr>, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj<ResultChoice> {
        match_args_in(rt, c, p, e, GoalArgs { values: [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] })
    }
}

/// Lean matches the last argument first, carrying each choice to the next argument.
fn match_args_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut choice: Obj<Choice>,
    p: Obj<lean::Expr>,
    e: Obj<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let fs = fns(rt);
    let (mut pattern, mut term) = (p.borrow(), e.borrow());
    while let ExprView::App(pa) = pattern.view(rt)? {
        let ExprView::App(ea) = term.view(rt)? else {
            // Lean's app projections supply the diagnostic for a malformed application spine.
            return rt.fallback_fn((choice, pattern.to_owned(), term.to_owned()).goal(context));
        };
        let pattern_arg = pa.arg(rt)?.to_owned();
        let term_arg = ea.arg(rt)?.to_owned();
        let out = rt.call_fn(fs.match_arg, (choice, pattern_arg, term_arg).goal(context))?;
        let Some(next) = out.borrow().ok().and_then(|opt| opt.get()) else {
            return Ok(out);
        };
        choice = next.to_owned();
        pattern = pa.fn_(rt)?;
        term = ea.fn_(rt)?;
    }
    Ok(some_choice(choice))
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed(
        "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?",
        match_arg::<C>(),
    );
    rt.over_typed(
        "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?",
        match_args::<C>(),
    );
}
