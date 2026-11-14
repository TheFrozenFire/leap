//! `split` on an `if` (Lean's `Elab/Tactic/Split.lean` and `Meta/Tactic/SplitIf.lean`): cases on
//! the condition of the first `if` in the target or a hypothesis, each case's `if`s on that
//! condition reduced by `if_pos`/`if_neg`/`dif_pos`/`dif_neg`.
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The first splittable application in `e`.
pub(super) enum Split {
    If(Expr),
    /// A matcher application.
    Match(Expr),
}

impl<C: Core> Elab<C> {
    /// `byCasesDec`'s goal tags: the goal's tag with `isTrue` and with `isFalse`.
    pub(super) fn by_cases_dec_tags(&mut self, g: u32) -> (Name, Name) {
        let tag = self.m.mdecl(g).user_name;
        (self.m.st().names.str(tag, "isTrue"), self.m.st().names.str(tag, "isFalse"))
    }

    /// `findIfToSplit?`: the condition of the first `ite`/`dite` in pre-order with a closed
    /// condition, an `if` in that condition first.
    pub(super) fn find_ite_cond(&mut self, e: Expr) -> Option<Expr> {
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
        let mut changed = false;
        for sg in [gp, gn] {
            let mut gs: Goals = vec![sg];
            changed |= self.simp_if(hyp, &mut gs)?;
            out.extend(gs);
        }
        if !changed {
            return err("split: failed to simplify the target using the new hypotheses");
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
    pub(super) fn find_split(&mut self, e: Expr) -> Option<Split> {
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
            // `Expr.find?`: the function's partial applications too (an `if` applied to further arguments).
            E::App(f, a) => {
                self.find_split_go(f, found, seen);
                self.find_split_go(a, found, seen);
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

    /// `simpIfTarget`/`simpIfLocalDecl` (`backward.split`): simp with `ite_eq_left`, `ite_eq_right`, `dite_eq_left` and
    /// `dite_eq_right`, their conditions discharged by the goal's hypotheses (`SplitIf.discharge?`), without dsimp
    /// or simprocs, the goal left open. Whether the goal changed.
    pub(super) fn simp_if(&mut self, hyp: Option<crate::name::Name>, goals: &mut Goals) -> R<bool> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let cfg = super::simp::SimpCfg { neutral: true, dsimp: false, fail_if_unchanged: false, ..Default::default() };
        let mut ctx = super::simp::SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.may_close_goal = false;
        for c in ["ite_eq_left", "ite_eq_right", "dite_eq_left", "dite_eq_right"] {
            let c = self.m.n(c);
            self.add_local_thm_pub(&mut ctx, c)?;
        }
        ctx.split_disch = Some((self.m.ctx_fvars(self.m.lctx()), false));
        let ng = match hyp {
            None => self.simp_target(&mut ctx, g)?,
            Some(n) => {
                let Some((x, _)) = self.resolve_local(n) else { return err("split at: the hypothesis is gone") };
                let x = self.m.fvar_id(x);
                self.simp_hyp_open(&mut ctx, g, x)?
            }
        };
        let ng = ng.expect("a goal left open");
        goals[0] = ng;
        Ok(ng != g)
    }
}
