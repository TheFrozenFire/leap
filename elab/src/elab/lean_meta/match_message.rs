//! Project a native match problem for Lean's `Problem.toMessageData`.
use super::*;
use crate::elab::matcher::{Alt, Example, Pattern, Problem};
use crate::expr::Expr;
use lean_rt::interp::R as RuntimeResult;

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn stuck_match_message(&mut self, problem: &Problem) -> Result<String, String> {
        let reference = self.get_ref().clone();
        let lctx = self.m.mdecl(problem.g).lctx;
        let mut roots = vec![self.m.st().mvar(problem.g)];
        roots.extend_from_slice(&problem.vars);
        for alt in &problem.alts {
            roots.push(alt.rhs);
            for &x in &alt.fvar_decls {
                roots.push(self.m.st().fvar(x));
            }
            for &(lhs, rhs) in &alt.cnstrs {
                roots.extend([lhs, rhs]);
            }
            for pattern in &alt.patterns {
                pattern_roots(&mut self.m, &mut roots, pattern);
            }
        }
        for example in &problem.examples {
            example_roots(&mut roots, example);
        }
        let mut meta = Meta::enter(self).ok_or("match problem rendering requires the Lean meta layer")?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &roots, |rt, spec| {
            let problem = lean_problem(rt, problem)?;
            let f = fun(rt, "Leap.stuckMatchMessage");
            rt.call_borrowing(f, &[spec.raw() as u64, problem.borrow().raw() as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        let result = result.map(|value| unsafe { str_ref(value.0) }.to_owned()).map_err(|ex| messages::ex_text(rt, &ex));
        drop(meta);
        result
    }
}

fn pattern_roots<C: Core>(m: &mut C, roots: &mut Vec<Expr>, pattern: &Pattern) {
    match pattern {
        Pattern::Inaccessible(e) | Pattern::Val(e) => roots.push(*e),
        Pattern::Var(x) => roots.push(m.st().fvar(*x)),
        Pattern::As(x, pattern, h) => {
            roots.extend([m.st().fvar(*x), m.st().fvar(*h)]);
            pattern_roots(m, roots, pattern);
        }
        Pattern::Ctor(_, levels, params, fields) => {
            roots.extend(levels.iter().map(|&u| m.st().sort(u)));
            roots.extend_from_slice(params);
            for field in fields { pattern_roots(m, roots, field); }
        }
        Pattern::ArrayLit(ty, elements) => {
            roots.push(*ty);
            for p in elements { pattern_roots(m, roots, p); }
        }
    }
}

fn example_roots(roots: &mut Vec<Expr>, example: &Example) {
    match example {
        Example::Val(e) => roots.push(*e),
        Example::Ctor(_, examples) | Example::ArrayLit(examples) => {
            for e in examples { example_roots(roots, e); }
        }
        Example::Var(_) | Example::Underscore => {}
    }
}

fn lean_problem<C: Core>(rt: &mut Rt<MetaHost<C>>, p: &Problem) -> RuntimeResult<Obj> {
    let alts: RuntimeResult<Vec<_>> = p.alts.iter().map(|alt| lean_alt(rt, alt)).collect();
    let alts = Obj::list(alts?.into_iter());
    let goal = handles::mvar_name(&mut rt.host, p.g);
    let vars = Obj::list(p.vars.iter().map(|&e| handles::expr(&mut rt.host, e)));
    let examples = Obj::list(p.examples.iter().map(|e| lean_example(&mut rt.host, e)));
    Ok(Obj::ctor(0, [goal, vars, alts, examples], 0))
}

fn lean_alt<C: Core>(rt: &mut Rt<MetaHost<C>>, alt: &Alt) -> RuntimeResult<Obj> {
    let get_decl = fun(rt, "Lean.LocalContext.get!");
    let decls: RuntimeResult<Vec<_>> = alt.fvar_decls.iter().map(|&x| {
        let ctx = rt.elab().m.fdecl(x).home;
        let lctx = state::lean_lctx(rt, ctx)?;
        let id = handles::fvar_name(&mut rt.host, x);
        owned(rt.call_borrowing(get_decl, &[lctx as u64, id.borrow().raw() as u64]))
    }).collect();
    let decls = Obj::list(decls?.into_iter());
    let host = &mut rt.host;
    let reference = unsafe { Obj::from_raw(syntax::to_lean(host, &Stx::missing())) };
    let idx = Obj::scalar(alt.idx);
    let rhs = handles::expr(host, alt.rhs);
    let patterns = Obj::list(alt.patterns.iter().map(|p| lean_pattern(host, p)));
    let constraints = Obj::list(alt.cnstrs.iter().map(|&(lhs, rhs)| {
        Obj::ctor(0, [handles::expr(host, lhs), handles::expr(host, rhs)], 0)
    }));
    let overlaps = Obj::array(alt.not_alt_idxs.iter().copied().map(Obj::scalar));
    Ok(Obj::ctor(0, [reference, idx, rhs, decls, patterns, constraints, overlaps], 0))
}

fn lean_pattern<C: Core>(host: &mut MetaHost<C>, pattern: &Pattern) -> Obj {
    match pattern {
        Pattern::Inaccessible(e) => Obj::ctor(0, [handles::expr(host, *e)], 0),
        Pattern::Var(x) => Obj::ctor(1, [handles::fvar_name(host, *x)], 0),
        Pattern::Ctor(name, levels, params, fields) => {
            let name = unsafe { Obj::from_raw(syntax::lean_name(host, *name)) };
            let levels = Obj::list(levels.iter().map(|&u| handles::level(host, u)));
            let params = Obj::list(params.iter().map(|&e| handles::expr(host, e)));
            let fields = Obj::list(fields.iter().map(|p| lean_pattern(host, p)));
            Obj::ctor(2, [name, levels, params, fields], 0)
        }
        Pattern::Val(e) => Obj::ctor(3, [handles::expr(host, *e)], 0),
        Pattern::ArrayLit(ty, elements) => {
            let ty = handles::expr(host, *ty);
            let elements = Obj::list(elements.iter().map(|p| lean_pattern(host, p)));
            Obj::ctor(4, [ty, elements], 0)
        }
        Pattern::As(x, pattern, h) => {
            let x = handles::fvar_name(host, *x);
            let pattern = lean_pattern(host, pattern);
            let h = handles::fvar_name(host, *h);
            Obj::ctor(5, [x, pattern, h], 0)
        }
    }
}

fn lean_example<C: Core>(host: &mut MetaHost<C>, e: &Example) -> Obj {
    match e {
        Example::Var(x) => Obj::ctor(0, [handles::fvar_name(host, *x)], 0),
        Example::Underscore => Obj::scalar(1),
        Example::Ctor(name, fields) => {
            let name = unsafe { Obj::from_raw(syntax::lean_name(host, *name)) };
            let fields = Obj::list(fields.iter().map(|e| lean_example(host, e)));
            Obj::ctor(2, [name, fields], 0)
        }
        Example::Val(e) => Obj::ctor(3, [handles::expr(host, *e)], 0),
        Example::ArrayLit(es) => Obj::ctor(4, [Obj::list(es.iter().map(|e| lean_example(host, e)))], 0),
    }
}
