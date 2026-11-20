//! Lean's `mkEqnTypes` (`Elab/PreDefinition/Eqns`): the statements of a definition's equation lemmas, from its
//! unfolding equation split at the `match`es on its parameters. Goals are kept as statements: a context of locals
//! in order and a target, transformed as Lean's tactics transform them (`Split.splitMatch` with its `unifyEqs`
//! substitutions, `Split.simpMatch`), then closed over by `saveEqn` and `simpEqnType`.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, Transparency, err};
use crate::name::Name;

/// A goal as a statement: its locals, oldest first, and its target.
#[derive(Clone)]
struct Goal {
    ctx: Vec<Expr>,
    target: Expr,
}

impl<C: Core> Elab<C> {
    /// Lean's `mkEqnTypes` from the unfolding statement's locals `xs` and equation `goal`; `decl_names` are the
    /// recursive clique's functions (empty for a non-recursive definition).
    pub(super) fn mk_eqn_types(&mut self, decl_names: &[Name], xs: &[Expr], goal: Expr) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        self.eqn_types_go(decl_names, Goal { ctx: xs.to_vec(), target: goal }, &mut out, 0)?;
        Ok(out)
    }

    fn eqn_types_go(&mut self, decl_names: &[Name], g: Goal, out: &mut Vec<Expr>, depth: usize) -> R<()> {
        if depth > 64 {
            return err("mkEqnTypes: too many nested splits");
        }
        if let Some(g2) = self.expand_rhs(&g)? {
            return self.eqn_types_go(decl_names, g2, out, depth + 1);
        }
        if self.should_use_simp_match(g.target)
            && let Some(g2) = self.simp_match_goal(&g)?
        {
            return self.eqn_types_go(decl_names, g2, out, depth + 1);
        }
        if let Some(gs) = self.split_match_goal(&g, decl_names)? {
            for g2 in gs {
                self.eqn_types_go(decl_names, g2, out, depth + 1)?;
            }
            return Ok(());
        }
        out.push(self.save_eqn(&g)?);
        Ok(())
    }

    /// Lean's `expandRHS?`: `let`s and metadata at the head of the right side reduced.
    fn expand_rhs(&mut self, g: &Goal) -> R<Option<Goal>> {
        let Some((_, lhs, rhs)) = self.match_eq(g.target) else { return Ok(None) };
        let mut r = rhs;
        let mut progress = false;
        loop {
            match self.m.st_ref().get(r) {
                E::Let(_, _, v, b, _) => r = self.m.st().instantiate1(b, v),
                E::MData(_, b) => r = b,
                _ => break,
            }
            progress = true;
        }
        if !progress {
            return Ok(None);
        }
        let target = self.mk_eq(lhs, r)?;
        Ok(Some(Goal { ctx: g.ctx.clone(), target }))
    }

    /// Lean's `shouldUseSimpMatch`: a matcher application with a constructor application as a discriminant.
    fn should_use_simp_match(&mut self, e: Expr) -> bool {
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some(ma) = self.match_matcher_app(x, false) {
                for d in ma.discrs.clone() {
                    if self.m.is_constructor_app(d).is_some() {
                        return true;
                    }
                }
            }
            match self.m.st_ref().get(x) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// Lean's `Split.simpMatch` on the target: matcher applications that reduce replaced by the alternative they
    /// select, outermost first.
    fn simp_match_goal(&mut self, g: &Goal) -> R<Option<Goal>> {
        self.realize_simp_congrs(g.target, None)?;
        let mut memo = rustc_hash::FxHashMap::default();
        let t = self.simp_match_visit_only(g.target, None, &mut memo);
        Ok((t != g.target).then(|| Goal { ctx: g.ctx.clone(), target: t }))
    }

    fn simp_match_visit_only(&mut self, e: Expr, only: Option<(Name, Name, &[Expr])>, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = memo.get(&e) {
            return r;
        }
        let r = if let Some(ma) = self.match_matcher_app(e, false)
            && only.is_none_or(|(m, _, _)| m == ma.matcher_name)
            && self.m.st_ref().ex.lbr(e) == 0
            && let Some(r) = match self.reduce_matcher_app(e) {
                Some(r) => Some(r),
                None => only.and_then(|(_, eqn, ctx)| self.rewrite_match_eqn(e, eqn, ctx)),
            }
        {
            r
        } else {
            match self.m.st_ref().get(e) {
                E::App(f, a) => {
                    let f2 = self.simp_match_visit_only(f, only, memo);
                    let a2 = self.simp_match_visit_only(a, only, memo);
                    self.m.st().app(f2, a2)
                }
                E::Lam(x, bi, t, b) => {
                    let t2 = self.simp_match_visit_only(t, only, memo);
                    let b2 = self.simp_match_visit_only(b, only, memo);
                    self.m.st().lam(x, bi, t2, b2)
                }
                E::Pi(x, bi, t, b) => {
                    let t2 = self.simp_match_visit_only(t, only, memo);
                    let b2 = self.simp_match_visit_only(b, only, memo);
                    self.m.st().pi(x, bi, t2, b2)
                }
                E::Let(x, t, v, b, nd) => {
                    let t2 = self.simp_match_visit_only(t, only, memo);
                    let v2 = self.simp_match_visit_only(v, only, memo);
                    let b2 = self.simp_match_visit_only(b, only, memo);
                    self.m.st().mk(E::Let(x, t2, v2, b2, nd))
                }
                E::MData(kv, x) => {
                    let x2 = self.simp_match_visit_only(x, only, memo);
                    self.m.st().mdata(kv, x2)
                }
                E::Proj(s, i, x) => {
                    let x2 = self.simp_match_visit_only(x, only, memo);
                    self.m.st().mk(E::Proj(s, i, x2))
                }
                _ => e,
            }
        };
        memo.insert(e, r);
        r
    }

    /// Lean's `reduceMatcher?`: the matcher applied to locals for its alternatives is reduced; when the result
    /// is one of them applied to arguments, the alternative applied to those, beta-reduced.
    pub(super) fn reduce_matcher_app(&mut self, e: Expr) -> Option<Expr> {
        let e = self.m.st().strip_mdata(e);
        let ma = self.match_matcher_app(e, false)?;
        let saved = self.m.lctx();
        let r = (|| {
            let f = self.m.st_ref().app_fn(e);
            let mut pre = ma.params.to_vec();
            pre.push(ma.motive);
            pre.extend(ma.discrs.iter().copied());
            let aux = self.m.st().apps(f, &pre);
            let ty = self.m.infer(aux).ok()?;
            let (hs, _) = self.forall_bounded(ty, ma.alts.len());
            let app = self.m.st().apps(aux, &hs);
            // `simpMatch` and `MatchEqs` run with `etaStruct := .none`.
            let r = self.m.with_eta_struct(false, |me| me.with_transparency(Transparency::Default, |me| me.whnf_core(app)));
            let (h, rargs) = self.m.st_ref().app_args(r);
            let j = hs.iter().position(|&x| x == h)?;
            let rargs = rargs.to_vec();
            Some((j, rargs))
        })();
        self.m.set_lctx(saved);
        let (j, rargs) = r?;
        let res = self.m.st().apps(ma.alts[j], &rargs);
        let res = self.m.st().apps(res, &ma.remaining);
        Some(self.m.st().head_beta(res))
    }

    /// Lean's `findMatchToSplit?`: a matcher application with a local discriminant, not under a binder it
    /// depends on, not inside a `.brecOn` or `WellFounded.fix`.
    fn find_match_to_split(&mut self, e: Expr, bad: &[Expr]) -> Option<Expr> {
        let fix = self.m.n("WellFounded.fix");
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let visit = self.m.st_ref().ex.lbr(x) > 0 || bad.contains(&x);
            if !visit {
                if let Some(ma) = self.match_matcher_app(x, false) {
                    if ma.discrs.iter().any(|&d| matches!(self.m.st_ref().get(d), E::FVar(_))) {
                        return Some(x);
                    }
                } else if let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(x))
                    && (c == fix || self.m.st_ref().names.last_str(c) == Some("brecOn"))
                {
                    continue;
                }
            }
            // Children in Lean's `findExt?` order: function before arguments, binder types before bodies.
            match self.m.st_ref().get(x) {
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        None
    }

    /// Lean's `splitMatch?`: the goal split at a `match` on locals, one goal per alternative.
    fn split_match_goal(&mut self, g: &Goal, decl_names: &[Name]) -> R<Option<Vec<Goal>>> {
        let _ = decl_names;
        let mut bad = Vec::new();
        while let Some(e) = self.find_match_to_split(g.target, &bad) {
            let s = self.m.save();
            match self.split_match_at(g, e) {
                Ok(gs) => return Ok(Some(gs)),
                Err(_) => {
                    self.m.restore(s);
                    bad.push(e);
                }
            }
        }
        Ok(None)
    }

    /// Lean's `Split.splitMatch` at `e`, for discriminants that are locals (`applyMatchSplitter`): per splitter
    /// alternative, its fields and overlap hypotheses introduced, the equations `discr = pattern` unified as
    /// `Cases.unifyEqs?` unifies them, and the target's applications of the matcher reduced (`simpMatchTargetCore`).
    /// An alternative whose equations have no solution gives no goal.
    fn split_match_at(&mut self, g: &Goal, e: Expr) -> R<Vec<Goal>> {
        let Some(ma) = self.match_matcher_app(e, false) else { return err("match application expected") };
        // `generalizeMatchPropDiscrs`: a proof discriminant becomes a new local, in the whole target.
        let mut gen_goal = g.clone();
        let mut e = e;
        for &d in &ma.discrs {
            if matches!(self.m.st_ref().get(d), E::FVar(_)) || !self.m.is_proof(d) {
                continue;
            }
            let ty = self.m.infer(d)?;
            let ty = self.m.instantiate_mvars(ty);
            let x = self.m.n("x");
            let x = self.inaccessible(x);
            let h = self.m.push_local(x, ty, None, crate::expr::BI::Default, false);
            gen_goal.ctx.push(h);
            gen_goal.target = self.m.st().replace(gen_goal.target, &mut |_, y, _| (y == d).then_some(h));
            e = self.m.st().replace(e, &mut |_, y, _| (y == d).then_some(h));
        }
        let Some(ma) = self.match_matcher_app(e, false) else { return err("match application expected") };
        // `generalizeMatchDiscrs`: unless every discriminant is a local, each becomes a new local `x` with an
        // equation `discr = x`, and the match is on the new locals.
        let mut discr_eqs: Vec<Name> = Vec::new();
        if !ma.discrs.iter().all(|&d| matches!(self.m.st_ref().get(d), E::FVar(_))) {
            let mut mt = self.m.infer(ma.motive)?;
            let mut vars = Vec::new();
            for &d in &ma.discrs {
                mt = self.whnf_forall_pub(mt);
                let E::Pi(x, _, dom, b) = self.m.st_ref().get(mt) else { return err("splitting a match: motive type") };
                let v = self.m.push_local(x, dom, None, crate::expr::BI::Default, false);
                mt = self.m.st().instantiate1(b, v);
                let _ = d;
                vars.push(v);
            }
            let mut eqs = Vec::new();
            for (&d, &v) in ma.discrs.iter().zip(&vars) {
                let t = self.mk_eq_heq(d, v)?;
                let n = self.m.n("h");
                let n = self.inaccessible(n);
                eqs.push(self.m.push_local(n, t, None, crate::expr::BI::Default, false));
                discr_eqs.push(n);
            }
            let (f, args) = self.m.st_ref().app_args(e);
            let mut args = args.to_vec();
            let first = ma.params.len() + 1;
            args[first..first + vars.len()].copy_from_slice(&vars);
            let e2 = self.m.st().apps(f, &args);
            gen_goal.target = self.m.st().replace(gen_goal.target, &mut |_, y, _| (y == e).then_some(e2));
            gen_goal.ctx.extend(vars.iter().copied());
            gen_goal.ctx.extend(eqs.iter().copied());
            e = e2;
        }
        let g = &gen_goal;
        let Some(ma) = self.match_matcher_app(e, false) else { return err("match application expected") };
        let mi = self.m.info().matchers.get(&ma.matcher_name).cloned().ok_or_else(|| crate::meta::Ex::Error("not a matcher".into()))?;
        if mi.discr_hnames.iter().any(|h| h.is_some()) {
            return err("splitting a match with discriminant equations is not supported yet");
        }
        let eqns = self.match_eqns(ma.matcher_name)?;
        let lps = self.m.find(ma.matcher_name).unwrap().lparams.clone();
        let sty = self.m.st().instantiate_lparams(eqns.splitter_type, &lps, &ma.matcher_levels);
        let t0 = self.instantiate_forall(sty, &ma.params)?;
        let nd = ma.discrs.len();
        let saved = self.m.lctx();
        let (xs, _) = self.forall_bounded(t0, 1 + nd + ma.alts.len());
        let alt_tys: Vec<Expr> = xs[1 + nd..].iter().map(|&h| self.m.fdecl(self.m.fvar_id(h)).ty).collect();
        let motive = xs[0];
        let motive_ty = self.m.fdecl(self.m.fvar_id(motive)).ty;
        self.m.set_lctx(saved);
        // `generalizeTargetsEq` and `introN` leave a local per discriminant in each alternative's context. Their
        // propositions can be relevant to `saveEqn`, even when the target does not mention these locals.
        let mut split_goal = g.clone();
        let mut taken: Vec<Name> = g.ctx.iter().map(|&x| self.m.fdecl(self.m.fvar_id(x)).name).collect();
        let mut t = motive_ty;
        for _ in 0..nd {
            let E::Pi(x, bi, dom, b) = self.m.st_ref().get(t) else { return err("splitting a match: motive type") };
            let x = self.unused_name(x, &taken);
            taken.push(x);
            let v = self.m.push_local(x, dom, None, bi, false);
            split_goal.ctx.push(v);
            t = self.m.st().instantiate1(b, v);
        }
        let g = &split_goal;
        let mut out = Vec::new();
        for (i, &alt_ty) in alt_tys.iter().enumerate() {
            let info = eqns.splitter_info.alt_infos[i].clone();
            let n = if info.has_unit_thunk { 1 } else { (info.num_fields + info.num_overlaps) as usize };
            // `introN` without `tactic.hygienic`: the binders' names unused in the goal's context.
            let mut used = taken.clone();
            let mut names = Vec::with_capacity(n);
            let mut t = alt_ty;
            for _ in 0..n {
                let E::Pi(x, _, _, b) = self.m.st_ref().get(t) else { break };
                let x = self.unused_name(x, &used);
                used.push(x);
                names.push(x);
                t = b;
            }
            let (ys, body) = self.forall_bounded_named(alt_ty, n, &names);
            let (f, pats) = self.m.st_ref().app_args(body);
            if f != motive || pats.len() != nd {
                return err("unexpected splitter alternative");
            }
            let mut g2 = Goal { ctx: g.ctx.clone(), target: g.target };
            if !info.has_unit_thunk {
                g2.ctx.extend(ys.iter().copied());
            }
            if let Some(g3) = self.unify_discr_eqs(g2, ma.discrs.to_vec(), pats.to_vec())? {
                let g3 = self.subst_discr_eq_stmts(g3, &discr_eqs)?;
                let target = self.simp_matcher_target(g3.target, ma.matcher_name, eqns.eqn_names[i], &g3.ctx)?;
                out.push(Goal { ctx: g3.ctx, target });
            }
        }
        Ok(out)
    }

    /// `Cases.unifyEqs?` on the equations `discrs[k] = pats[k]`, in order: `x = y` replaces the newer local by
    /// the older, `x = t` and `t = x` substitute `x`, definitionally equal sides are skipped, and constructor
    /// applications are unified by `injection` (none when the constructors differ).
    fn unify_discr_eqs(&mut self, g: Goal, discrs: Vec<Expr>, pats: Vec<Expr>) -> R<Option<Goal>> {
        let mut g = g;
        let mut eqs: std::collections::VecDeque<(Expr, Expr)> = discrs.into_iter().zip(pats).collect();
        while let Some((a, b)) = eqs.pop_front() {
            let pos = |g: &Goal, x: Expr| g.ctx.iter().position(|&z| z == x);
            let is_fv = |me: &Self, x: Expr| matches!(me.m.st_ref().get(x), E::FVar(_));
            let sub = if a == b {
                None
            } else if is_fv(self, a) && is_fv(self, b) {
                Some(if pos(&g, a) < pos(&g, b) { (b, a) } else { (a, b) })
            } else if is_fv(self, a) && !self.has_local(b, a) {
                Some((a, b))
            } else if is_fv(self, b) && !self.has_local(a, b) {
                Some((b, a))
            } else {
                None
            };
            if let Some((v, t)) = sub {
                let subst = self.subst_goal(&mut g, v, t)?;
                for (x, y) in eqs.iter_mut() {
                    *x = self.subst_locals(*x, &subst);
                    *y = self.subst_locals(*y, &subst);
                }
                continue;
            }
            if self.m.with_transparency(Transparency::Default, |m| m.is_def_eq(a, b)).unwrap_or(false) {
                continue;
            }
            match (self.m.is_constructor_app(a), self.m.is_constructor_app(b)) {
                (Some(c), Some(d)) if c != d => return Ok(None),
                (Some(_), Some(_)) => {
                    let ca = self.m.st_ref().const_name(self.m.st_ref().app_fn(a));
                    let cb = self.m.st_ref().const_name(self.m.st_ref().app_fn(b));
                    let np = ca.filter(|_| ca == cb).and_then(|c| self.m.find(c)).and_then(|k| match &k.kind {
                        crate::env::Kind::Ctor { nparams, .. } => Some(*nparams as usize),
                        _ => None,
                    });
                    let Some(np) = np else { return err("splitting a match: literal equations are not supported yet") };
                    let xa = self.m.st_ref().app_args(a).1[np..].to_vec();
                    let xb = self.m.st_ref().app_args(b).1[np..].to_vec();
                    for (x, y) in xa.into_iter().zip(xb).rev() {
                        eqs.push_front((x, y));
                    }
                }
                _ => return err("splitting a match: dependent elimination failed"),
            }
        }
        Ok(Some(g))
    }

    /// `simpMatchTargetCore` for the matcher `m`: its applications in `e`, outermost first, reduced to the
    /// alternative they select (`reduceRecMatcher?`).
    fn simp_matcher_target(&mut self, e: Expr, m: Name, eqn: Name, ctx: &[Expr]) -> R<Expr> {
        // `simpMatchCore` is a simp pass: the congruence theorems its visit realizes.
        self.realize_simp_congrs(e, Some(m))?;
        let mut memo = rustc_hash::FxHashMap::default();
        Ok(self.simp_match_visit_only(e, Some((m, eqn, ctx)), &mut memo))
    }

    /// `simpMatchCore`'s rewrite by the match equation `eqn`: its left side unified with `e` at reducible
    /// transparency, its hypotheses discharged by locals of `ctx`, and the instantiated right side returned.
    fn rewrite_match_eqn(&mut self, e: Expr, eqn: Name, ctx: &[Expr]) -> Option<Expr> {
        let ma = self.match_matcher_app(e, false)?;
        let (ty, lps) = self.m.find(eqn).map(|c| (c.ty, c.lparams.clone()))?;
        let ty = self.m.st().instantiate_lparams(ty, &lps, &ma.matcher_levels);
        let s = self.m.save();
        let r = (|| {
            let mut pre = ma.params.to_vec();
            pre.push(ma.motive);
            let mut t = self.instantiate_forall(ty, &pre).ok()?;
            let n_ys = self.binders(t) - ma.alts.len() - self.hyp_count(t);
            for _ in 0..n_ys {
                let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return None };
                let mv = self.m.new_mvar(d, crate::meta::MKind::Natural);
                t = self.m.st().instantiate1(b, mv);
            }
            t = self.instantiate_forall(t, &ma.alts).ok()?;
            let mut hyps = Vec::new();
            while let E::Pi(_, _, d, b) = self.m.st_ref().get(t) {
                hyps.push(d);
                t = self.m.st().instantiate1(b, d);
            }
            let (_, lhs, rhs) = self.match_eq(t)?;
            if !self.m.with_eta_struct(false, |m| m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(lhs, e))).ok()? {
                return None;
            }
            for h in hyps {
                let h = self.m.instantiate_mvars(h);
                let found = ctx.iter().any(|&z| {
                    let zt = self.m.fdecl(self.m.fvar_id(z)).ty;
                    self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(zt, h)).unwrap_or(false)
                });
                if !found {
                    return None;
                }
            }
            let rhs = self.m.instantiate_mvars(rhs);
            Some(self.m.st().head_beta(rhs))
        })();
        if r.is_none() {
            self.m.restore(s);
        }
        r
    }

    /// The number of leading binders of `t`.
    fn binders(&mut self, t: Expr) -> usize {
        let mut n = 0;
        let mut t = t;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            n += 1;
            t = b;
        }
        n
    }

    /// The number of overlap hypotheses of a match equation's statement from the pattern variables on: its
    /// trailing non-dependent binders (the equation mentions every pattern variable and alternative).
    fn hyp_count(&mut self, t: Expr) -> usize {
        let mut deps = Vec::new();
        let mut x = t;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(x) {
            deps.push(self.m.st_ref().has_loose_bvar(b, 0));
            x = b;
        }
        deps.iter().rev().take_while(|&&d| !d).count()
    }

    /// `v := t` in the goal, as `substCore` does: `v` dropped, the later locals depending on it made again with
    /// the substitution and moved to the end, the target substituted. Returns the substitution of locals made.
    /// `substDiscrEqs`: each generalization equation `discr = x` (named `names`) still in the goal substituted where a
    /// side is a local the other does not mention, the left side first (`substCore` without, then with `symm`),
    /// and dropped; one between terms stays a hypothesis.
    fn subst_discr_eq_stmts(&mut self, g: Goal, names: &[Name]) -> R<Goal> {
        let mut g = g;
        for &n in names {
            let Some(h) = g.ctx.iter().copied().find(|&x| self.m.fdecl(self.m.fvar_id(x)).name == n) else { continue };
            let ty = self.m.fdecl(self.m.fvar_id(h)).ty;
            let ty = self.m.instantiate_mvars(ty);
            let Some((_, a, b)) = self.match_eq(ty) else { continue };
            let in_ctx = |g: &Goal, x: Expr| g.ctx.contains(&x);
            let sub = if in_ctx(&g, a) && !self.has_local(b, a) {
                Some((a, b))
            } else if in_ctx(&g, b) && !self.has_local(a, b) {
                Some((b, a))
            } else {
                None
            };
            let Some((v, t)) = sub else { continue };
            self.subst_goal(&mut g, v, t)?;
            g.ctx.retain(|&x| self.m.fdecl(self.m.fvar_id(x)).name != n);
        }
        Ok(g)
    }

    fn subst_goal(&mut self, g: &mut Goal, v: Expr, t: Expr) -> R<Vec<(Expr, Expr)>> {
        let Some(pos) = g.ctx.iter().position(|&z| z == v) else { return err("subst: not a local of the goal") };
        let mut subst: Vec<(Expr, Expr)> = vec![(v, t)];
        let mut keep = g.ctx[..pos].to_vec();
        let mut moved = Vec::new();
        for &z in &g.ctx[pos + 1..] {
            let d = self.m.fdecl(self.m.fvar_id(z)).clone();
            let ty = self.subst_locals(d.ty, &subst);
            let val = d.val.map(|w| self.subst_locals(w, &subst));
            if ty != d.ty || val != d.val {
                let z2 = self.m.push_local(d.name, ty, val, d.bi, d.nondep);
                subst.push((z, z2));
                moved.push(z2);
            } else {
                keep.push(z);
            }
        }
        keep.extend(moved);
        g.ctx = keep;
        g.target = self.subst_locals(g.target, &subst);
        Ok(subst)
    }

    fn subst_locals(&mut self, e: Expr, subst: &[(Expr, Expr)]) -> Expr {
        let mut e = e;
        for &(x, v) in subst {
            if self.has_local(e, x) {
                let i = self.m.fvar_id(x);
                e = self.replace_fvar(e, i, v);
            }
        }
        e
    }

    /// Lean's `saveEqn`: the goal closed over the locals its target mentions, their dependencies, and the
    /// propositions about them that are not just equations eliminating a local, then `simpEqnType`.
    fn save_eqn(&mut self, g: &Goal) -> R<Expr> {
        let target = self.m.instantiate_mvars(g.target);
        let mut set: Vec<Expr> = Vec::new();
        let mut add = |me: &mut Self, set: &mut Vec<Expr>, e: Expr| {
            for &z in &g.ctx {
                if !set.contains(&z) && me.has_local(e, z) {
                    set.push(z);
                }
            }
        };
        add(self, &mut set, target);
        for &z in g.ctx.iter().rev() {
            if set.contains(&z) {
                let t = self.m.fdecl(self.m.fvar_id(z)).ty;
                add(self, &mut set, t);
            }
        }
        // `saveEqn` sorts the target's dependencies once. Additional relevant propositions and their
        // dependencies are appended, so they do not take names before the target's own binders during `intros`.
        let mut set: Vec<Expr> = g.ctx.iter().copied().filter(|z| set.contains(z)).collect();
        loop {
            let mut modified = false;
            for &z in &g.ctx {
                if set.contains(&z) {
                    continue;
                }
                let t = self.m.fdecl(self.m.fvar_id(z)).ty;
                if !self.m.is_prop(t) || self.is_irrelevant(&set, t) {
                    continue;
                }
                modified = true;
                self.push_decl(g, &mut set, z);
            }
            if !modified {
                break;
            }
        }
        let ty = self.m.mk_forall(&set, target)?;
        self.simp_eqn_type(ty)
    }

    fn push_decl(&mut self, g: &Goal, set: &mut Vec<Expr>, z: Expr) {
        let t = self.m.fdecl(self.m.fvar_id(z)).ty;
        for &w in &g.ctx {
            if !set.contains(&w) && self.has_local(t, w) {
                self.push_decl(g, set, w);
            }
        }
        if !set.contains(&z) {
            set.push(z);
        }
    }

    /// `saveEqn`'s `isIrrelevant`.
    fn is_irrelevant(&mut self, set: &[Expr], t: Expr) -> bool {
        if !set.iter().any(|&z| self.has_local(t, z)) {
            return true;
        }
        if let Some((_, l, r)) = self.match_eq(t) {
            let free = |me: &Self, x: Expr| matches!(me.m.st_ref().get(x), E::FVar(_)) && !set.contains(&x);
            return free(self, l) || free(self, r);
        }
        false
    }

    /// Lean's `simpEqnType`: named patterns and trivial hypotheses eliminated.
    fn simp_eqn_type(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let (ys, body) = self.m.forall_telescope_reducing(ty);
            let proof_vars = self.named_pattern_proofs(body);
            let mut t = self.unfold_named_pattern(body);
            let mut eliminated: Vec<Expr> = Vec::new();
            for &y in ys.iter().rev() {
                let yt = self.m.fdecl(self.m.fvar_id(y)).ty;
                if proof_vars.contains(&y) {
                    let Some((_, x, rhs)) = self.match_eq(yt) else { return err("unexpected hypothesis in alternative") };
                    if !matches!(self.m.st_ref().get(x), E::FVar(_)) {
                        return err("unexpected hypothesis in alternative");
                    }
                    eliminated.push(x);
                    let xi = self.m.fvar_id(x);
                    t = self.replace_fvar(t, xi, rhs);
                } else if eliminated.contains(&y) {
                    if self.has_local(t, y) {
                        t = self.m.mk_forall(&[y], t)?;
                    }
                } else {
                    if let Some((_, l, r)) = self.match_eq(yt)
                        && self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(l, r)).unwrap_or(false)
                    {
                        if !self.has_local(t, y) {
                            continue;
                        }
                        if !self.lhs_depends_on(t, y) {
                            let refl = self.mk_eq_refl(l)?;
                            let yi = self.m.fvar_id(y);
                            t = self.replace_fvar(t, yi, refl);
                            continue;
                        }
                    }
                    t = self.m.mk_forall(&[y], t)?;
                }
            }
            Ok(t)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The locals `h` of the `namedPattern _ _ _ h` in `e`.
    fn named_pattern_proofs(&mut self, e: Expr) -> Vec<Expr> {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut out = Vec::new();
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (f, args) = st.app_args(x);
            if st.const_name(f) == Some(np) && args.len() == 4 && matches!(st.get(args[3]), E::FVar(_)) && !out.contains(&args[3]) {
                out.push(args[3]);
            }
            match st.get(x) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        out
    }

    /// `lhsDependsOn`: whether the left side of the equation under `t`'s binders mentions `y`.
    fn lhs_depends_on(&mut self, t: Expr, y: Expr) -> bool {
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope(t);
        let r = match self.match_eq(body) {
            Some((_, l, _)) => self.has_local(l, y),
            None => self.has_local(body, y),
        };
        self.m.set_lctx(saved);
        r
    }
}
