//! `split` on an `if` (Lean's `Elab/Tactic/Split.lean` and `Meta/Tactic/SplitIf.lean`): cases on
//! the condition of the first `if` in the target or a hypothesis, each case's `if`s on that
//! condition reduced by `if_pos`/`if_neg`/`dif_pos`/`dif_neg`.
use super::Elab;
use super::tactic::{Goals, Rule};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::syntax::Syntax;

/// The first splittable application in `e`.
enum Split {
    If(Expr),
    Match,
}

impl<C: Core> Elab<C> {
    /// `split (at h)?`.
    pub(super) fn tac_split(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return err("split: a term to split is not supported");
        }
        let g = self.main_goal_pub(goals)?;
        let target = self.goal_type(g);
        let loc = stx.arg(2);
        let hyp = if loc.nargs() == 0 {
            None
        } else {
            let l = loc.arg(0).arg(1);
            if l.kind() == self.k.tactic_location_wildcard || l.arg(0).nargs() != 1 || l.arg(1).nargs() > 0 {
                return err("split: one hypothesis or the target expected");
            }
            let Some(n) = l.arg(0).arg(0).ident_name() else { return err("split at: hypothesis expected") };
            if self.resolve_local(n).is_none() {
                return err("split at: unknown hypothesis");
            }
            Some(n)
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
            Some(Split::Match) => return err("split: splitting a match is not supported"),
            None => return err("split: no `if` or `match` to split"),
        };
        let h = self.m.n("h");
        let h = self.inaccessible(h);
        let (gp, gn) = self.by_cases_core(g, cond, h)?;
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
                    *found = Some(Split::Match);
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
            E::Proj(_, _, x) => self.find_split_go(x, found, seen),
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
            let Some(app) = self.find_if_on(e, cond, &mut rustc_hash::FxHashSet::default()) else { return Ok(()) };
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
            if (n == "ite" || n == "dite") && args.len() == 5 && args[1] == cond && self.m.st_ref().ex.lbr(e) == 0 {
                return Some(e);
            }
        }
        match self.m.st_ref().get(e) {
            E::App(..) => std::iter::once(f).chain(args).find_map(|a| self.find_if_on(a, cond, seen)),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.find_if_on(t, cond, seen).or_else(|| self.find_if_on(b, cond, seen)),
            E::Let(_, t, v, b, _) => self.find_if_on(t, cond, seen).or_else(|| self.find_if_on(v, cond, seen)).or_else(|| self.find_if_on(b, cond, seen)),
            E::Proj(_, _, x) => self.find_if_on(x, cond, seen),
            _ => None,
        }
    }
}
