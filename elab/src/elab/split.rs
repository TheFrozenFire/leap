//! `split` on an `if` (Lean's `Elab/Tactic/Split.lean` and `Meta/Tactic/SplitIf.lean`): cases on
//! the condition of the first `if` in the target or a hypothesis, each case's `if`s on that
//! condition reduced by `if_pos`/`if_neg`/`dif_pos`/`dif_neg`.
use super::Elab;
use super::tactic::{Goals, Rule};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The first splittable application in `e`.
enum Split {
    If(Expr),
    /// A matcher application.
    Match(Expr),
}

impl<C: Core> Elab<C> {
    /// Mathlib's `split_ifs (at loc)? (with xs)?` (`splitIfsCore`): `by_cases` on the condition of
    /// the first `if` at the locations (inner `if`s in conditions first), the `if`s reduced in each
    /// case, again on each case until no condition is new; a condition a hypothesis already
    /// decides is only reduced.
    pub(super) fn tac_split_ifs(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let loc = stx.arg(1);
        let mut names: std::collections::VecDeque<Name> = if stx.arg(2).nargs() > 0 {
            stx.arg(2).arg(1).args().iter().map(|a| a.ident_name().or_else(|| a.arg(0).ident_name()).unwrap_or_else(|| self.m.n("_"))).collect()
        } else {
            Default::default()
        };
        let g = self.main_goal_pub(goals)?;
        let mut gs = vec![g];
        self.split_ifs_core(&loc, &mut names, &[], &mut gs)?;
        goals.splice(0..1, gs);
        Ok(())
    }

    fn split_ifs_core(&mut self, loc: &Syntax, names: &mut std::collections::VecDeque<Name>, done: &[Expr], goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let Some(cond) = self.split_ifs_cond(g, loc)? else { return err("split_ifs: no if-then-else conditions to split") };
        let (f, a) = self.m.st_ref().app_args(cond);
        let cond = if self.m.st_ref().const_name(f) == Some(self.m.n("Not")) && a.len() == 1 { a[0] } else { cond };
        if done.contains(&cond) {
            return Ok(());
        }
        let mut done2 = done.to_vec();
        done2.push(cond);
        let cases = if self.split_ifs_known(g, cond) {
            vec![g]
        } else {
            let name = names.pop_front().unwrap_or_else(|| {
                let h = self.m.n("h");
                self.inaccessible(h)
            });
            let tags = self.by_cases_dec_tags(g);
            let (gp, gn) = self.by_cases_core(g, cond, name, tags)?;
            vec![gp, gn]
        };
        let mut out = Vec::new();
        for c in cases {
            // `reduceIfsAt`, then the rest on each goal left (`andThenOnSubgoals … <|> pure ()`).
            let mut gs = vec![c];
            self.split_ifs_reduce(loc, &mut gs)?;
            for h in gs {
                let mut one = vec![h];
                let s = self.save_elab();
                if self.split_ifs_core(loc, names, &done2, &mut one).is_err() {
                    self.restore_elab(&s);
                    one = vec![h];
                }
                out.extend(one);
            }
        }
        goals.splice(0..1, out);
        Ok(())
    }

    /// `findIfCondAt`: the condition to split at the first location (the target first) that has one.
    fn split_ifs_cond(&mut self, g: u32, loc: &Syntax) -> R<Option<Expr>> {
        let target = self.goal_type(g);
        let (hyps, tgt) = match self.expand_location(loc) {
            Some((hs, t)) => {
                let mut xs = Vec::new();
                for h in &hs {
                    let Some(n) = h.ident_name() else { return err("split_ifs at: hypothesis expected") };
                    let Some((x, _)) = self.resolve_local(n) else { return err("split_ifs at: unknown hypothesis") };
                    xs.push(self.m.fvar_id(x));
                }
                (xs, t)
            }
            None => (self.m.ctx_fvars(self.m.lctx()), true),
        };
        let mut cands = Vec::new();
        if tgt {
            cands.push(target);
        }
        for x in hyps {
            let t = self.m.fdecl(x).ty;
            cands.push(self.m.instantiate_mvars(t));
        }
        for e in cands {
            if let Some(c) = self.find_ite_cond(e) {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }

    /// `byCasesDec`'s goal tags: the goal's tag with `isTrue` and with `isFalse`.
    fn by_cases_dec_tags(&mut self, g: u32) -> (Name, Name) {
        let tag = self.m.mdecl(g).user_name;
        (self.m.st().names.str(tag, "isTrue"), self.m.st().names.str(tag, "isFalse"))
    }

    /// `findIfToSplit?`: the condition of the first `ite`/`dite` in pre-order with a closed
    /// condition, an `if` in that condition first.
    fn find_ite_cond(&mut self, e: Expr) -> Option<Expr> {
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = self.m.st_ref().app_args(e);
            if let Some(c) = self.m.st_ref().const_name(f)
                && (c == self.m.k().ite || c == self.m.k().dite)
                && args.len() == 5
                && self.m.st_ref().ex.lbr(args[1]) == 0
            {
                return Some(self.find_ite_cond(args[1]).unwrap_or(args[1]));
            }
            match self.m.st_ref().get(e) {
                E::App(..) => {
                    for &a in args.iter().rev() {
                        stack.push(a);
                    }
                    stack.push(f);
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        None
    }

    /// `valueKnown`: a hypothesis is the condition or its negation.
    fn split_ifs_known(&mut self, g: u32, cond: Expr) -> bool {
        self.goal_type(g);
        let not = self.mk_const_app("Not", &[], &[cond]);
        self.m.ctx_fvars(self.m.lctx()).into_iter().any(|x| {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            t == cond || t == not
        })
    }

    /// `reduceIfsAt`: simp with `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` and
    /// `reduceCtorEq` at the locations, without dsimp or failing when nothing changes.
    fn split_ifs_reduce(&mut self, loc: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let cfg = super::simp::SimpCfg { neutral: true, dsimp: false, fail_if_unchanged: false, ..Default::default() };
        let mut ctx = super::simp::SimpCtx::new(Vec::new(), cfg);
        ctx.simproc_only = Some("reduceCtorEq");
        for c in ["ite_eq_left", "ite_eq_right", "dite_eq_left", "dite_eq_right"] {
            let c = self.m.n(c);
            self.add_local_thm_pub(&mut ctx, c)?;
        }
        ctx.split_disch = Some(self.m.ctx_fvars(self.m.lctx()));
        self.simp_location_pub(&mut ctx, loc, goals)
    }

    /// `split (at h)?`.
    pub(super) fn tac_split(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return err("split: a term to split is not supported");
        }
        let g = self.main_goal_pub(goals)?;
        let target = self.goal_type(g);
        let hyp = match self.expand_location(&stx.arg(2)) {
            Some((hs, true)) if hs.is_empty() => None,
            Some((hs, false)) if hs.len() == 1 => {
                let Some(n) = hs[0].ident_name() else { return err("split at: hypothesis expected") };
                if self.resolve_local(n).is_none() {
                    return err("split at: unknown hypothesis");
                }
                Some(n)
            }
            // `at *` (`Location.wildcard`): the first non-dependent propositional hypothesis that splits, else
            // the target.
            None => self.split_wildcard_hyp(g),
            _ => return err("split: one hypothesis or the target expected"),
        };
        let e = match hyp {
            None => target,
            Some(n) => {
                let (x, _) = self.resolve_local(n).unwrap();
                let x = self.m.fvar_id(x);
                let t = self.m.fdecl(x).ty;
                self.m.instantiate_mvars(t)
            }
        };
        let cond = match self.find_split(e) {
            Some(Split::If(c)) => c,
            Some(Split::Match(m)) => {
                // `splitMatch` on the target, or (`splitLocalDecl?`) with the hypothesis reverted and introduced again.
                let gs = match hyp {
                    None => self.split_match(g, m)?,
                    Some(n) => {
                        let (x, _) = self.resolve_local(n).unwrap();
                        let x = self.m.fvar_id(x);
                        let (xs, g2) = self.revert(g, &[x], true)?;
                        let mut out = Vec::new();
                        for sg in self.split_match(g2, m)? {
                            out.push(self.intro_n(sg, xs.len(), &[], false, true)?.1);
                        }
                        out
                    }
                };
                goals.splice(0..1, gs);
                return Ok(());
            }
            None => return err("split: no `if` or `match` to split"),
        };
        let h = self.m.n("h");
        let h = self.inaccessible(h);
        let tags = self.by_cases_dec_tags(g);
        let (gp, gn) = self.by_cases_core(g, cond, h, tags)?;
        let mut out = Vec::new();
        for (sg, pos) in [(gp, true), (gn, false)] {
            let mut gs: Goals = vec![sg];
            self.goal_type(sg);
            let lctx = self.m.lctx();
            let Some(&hv) = self.m.ctx_fvars(lctx).last() else { unreachable!() };
            let hv = self.m.st().fvar(hv);
            self.simp_if(cond, hv, pos, hyp, &mut gs)?;
            out.extend(gs);
        }
        goals.splice(0..1, out);
        Ok(())
    }

    /// The hypothesis `split at *` splits: the first of `getNondepPropHyps` with an `if` or a `match` to split,
    /// named by its user name.
    fn split_wildcard_hyp(&mut self, g: u32) -> Option<crate::name::Name> {
        for x in self.nondep_prop_hyps(g) {
            let n = self.m.fdecl(x).name;
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            if self.find_split(t).is_some() && self.resolve_local(n).is_some_and(|(e, _)| self.m.fvar_id(e) == x) {
                return Some(n);
            }
        }
        None
    }

    /// Lean's `findSplit?` for `if`s and matches: the first candidate in pre-order whose
    /// condition (discriminants) has no loose bound variables, an `if` in an `if`'s condition first.
    fn find_split(&mut self, e: Expr) -> Option<Split> {
        let mut found = None;
        self.find_split_go(e, &mut found, &mut rustc_hash::FxHashSet::default());
        match found {
            Some(Split::If(c)) => Some(match self.find_split(c) {
                Some(Split::If(c2)) => Split::If(c2),
                _ => Split::If(c),
            }),
            r => r,
        }
    }
    fn find_split_go(&mut self, e: Expr, found: &mut Option<Split>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if found.is_some() || !seen.insert(e) {
            return;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let n = self.m.st_ref().names.display(c);
            if (n == "ite" || n == "dite") && args.len() == 5 && self.m.st_ref().ex.lbr(args[1]) == 0 {
                *found = Some(Split::If(args[1]));
                return;
            }
            if let Some(mi) = self.m.info().matchers.get(&c) {
                let np = mi.num_params as usize + 1;
                let nd = mi.num_discrs as usize;
                if args.len() >= np + nd + mi.alt_num_params.len() && args[np..np + nd].iter().all(|&d| self.m.st_ref().ex.lbr(d) == 0) {
                    *found = Some(Split::Match(e));
                    return;
                }
            }
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                self.find_split_go(f, found, seen);
                for a in args {
                    self.find_split_go(a, found, seen);
                }
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.find_split_go(t, found, seen);
                self.find_split_go(b, found, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.find_split_go(t, found, seen);
                self.find_split_go(v, found, seen);
                self.find_split_go(b, found, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.find_split_go(x, found, seen),
            _ => {}
        }
    }

    /// `simpIfTarget`/`simpIfLocalDecl`: rewrite the closed `if`s on `cond` by `hc : cond` (`pos`) or
    /// `hc : ¬cond`, until none is left.
    fn simp_if(&mut self, cond: Expr, hc: Expr, pos: bool, hyp: Option<crate::name::Name>, goals: &mut Goals) -> R<()> {
        loop {
            let g = self.main_goal_pub(goals)?;
            let target = self.goal_type(g);
            let x = match hyp {
                None => None,
                Some(n) => {
                    let Some((x, _)) = self.resolve_local(n) else { return err("split at: the hypothesis is gone") };
                    Some(self.m.fvar_id(x))
                }
            };
            let e = match x {
                None => target,
                Some(x) => {
                    let t = self.m.fdecl(x).ty;
                    self.m.instantiate_mvars(t)
                }
            };
            let Some(app) = self.find_if_on(e, cond, &mut rustc_hash::FxHashSet::default()) else {
                // `simpIfTarget` is a simp pass: the congruence theorems its visit realizes.
                return self.realize_simp_congrs(e);
            };
            let (f, args) = self.m.st_ref().app_args(app);
            let us = match self.m.st_ref().get(f) {
                E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
                _ => unreachable!(),
            };
            let dite = self.m.st_ref().names.display(self.m.st_ref().const_name(f).unwrap()) == "dite";
            let lemma = match (dite, pos) {
                (false, true) => "if_pos",
                (false, false) => "if_neg",
                (true, true) => "dif_pos",
                (true, false) => "dif_neg",
            };
            // `if_pos {c} {h : Decidable c} (hc : c) {α} {t e : α}`.
            let pf = self.mk_const_app(lemma, &us, &[args[1], args[2], hc, args[0], args[3], args[4]]);
            match x {
                None => self.rewrite_target(Rule::Term(pf), false, goals)?,
                Some(x) => self.rewrite_hyp(Rule::Term(pf), false, x, goals)?,
            }
        }
    }

    /// The first closed `ite`/`dite` application on `cond` in `e`.
    fn find_if_on(&mut self, e: Expr, cond: Expr, seen: &mut rustc_hash::FxHashSet<Expr>) -> Option<Expr> {
        if !seen.insert(e) {
            return None;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let n = self.m.st_ref().names.display(c);
            // The condition up to binder names (`Expr.eqv`, Lean's `==`).
            if (n == "ite" || n == "dite") && args.len() == 5 && self.alpha_eq(args[1], cond) && self.m.st_ref().ex.lbr(e) == 0 {
                return Some(e);
            }
        }
        match self.m.st_ref().get(e) {
            E::App(..) => std::iter::once(f).chain(args).find_map(|a| self.find_if_on(a, cond, seen)),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.find_if_on(t, cond, seen).or_else(|| self.find_if_on(b, cond, seen)),
            E::Let(_, t, v, b, _) => self.find_if_on(t, cond, seen).or_else(|| self.find_if_on(v, cond, seen)).or_else(|| self.find_if_on(b, cond, seen)),
            E::Proj(_, _, x) | E::MData(_, x) => self.find_if_on(x, cond, seen),
            _ => None,
        }
    }
}
