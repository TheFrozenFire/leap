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

    pub(super) fn find_ite_cond(&mut self, e: Expr) -> Option<Expr> {
        match self.find_split_kind(e, false, &[])? {
            Split::If(c) => Some(c),
            Split::Match(_) => unreachable!(),
        }
    }

    /// `split (at h)?`.
    pub(super) fn tac_split(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return err("split: a term to split is not supported");
        }
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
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
        let gs = if let Some(n) = hyp {
            let (x, _) = self.resolve_local(n).unwrap();
            let x = self.m.fvar_id(x);
            let ty = self.m.fdecl(x).ty;
            match self.find_split(ty) {
                Some(Split::If(cond)) => self.split_if_at(g, Some(n), cond)?,
                Some(Split::Match(m)) => {
                    let (xs, g2) = self.revert(g, &[x], true)?;
                    let mut out = Vec::new();
                    for sg in self.split_match(g2, m)? {
                        out.push(self.intro_n(sg, xs.len(), &[], false, true)?.1);
                    }
                    out
                }
                None => return err("split: no `if` or `match` to split"),
            }
        } else if let Some(gs) = self.split_target(g)? {
            gs
        } else {
            return err("split: no `if` or `match` to split");
        };
        goals.splice(0..1, gs);
        Ok(())
    }

    /// Lean's `splitTarget?`: when a match cannot be generalized in the target,
    /// try the remaining candidates in the same traversal order.
    pub(super) fn split_target(&mut self, g: u32) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let mut excluded = Vec::new();
        while let Some(candidate) = self.find_split_kind(target, true, &excluded) {
            match candidate {
                Split::If(cond) => return self.split_if_at(g, None, cond).map(Some),
                Split::Match(m) => {
                    let saved = self.save_elab();
                    match self.split_match(g, m) {
                        Ok(goals) => return Ok(Some(goals)),
                        Err(_) => {
                            self.restore_elab(&saved);
                            self.goal_type(g);
                            excluded.push(m);
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn split_if_at(&mut self, g: u32, hyp: Option<Name>, cond: Expr) -> R<Goals> {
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
        Ok(out)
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

    /// Lean's `findSplit?` prefers a split inside the condition of a candidate conditional.
    pub(super) fn find_split(&mut self, e: Expr) -> Option<Split> {
        self.find_split_kind(e, true, &[])
    }

    fn find_split_kind(&mut self, e: Expr, matchers: bool, excluded: &[Expr]) -> Option<Split> {
        let e = self.m.instantiate_mvars(e);
        match self.split_candidate(e, matchers, excluded, &mut Default::default())? {
            Split::If(c) => self.find_split_kind(c, matchers, excluded).or(Some(Split::If(c))),
            found => Some(found),
        }
    }

    fn split_candidate(&mut self, e: Expr, matchers: bool, excluded: &[Expr], seen: &mut rustc_hash::FxHashSet<Expr>) -> Option<Split> {
        if !seen.insert(e) {
            return None;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            if (c == self.m.k().ite || c == self.m.k().dite) && args.len() >= 5 && self.m.st_ref().ex.lbr(args[1]) == 0 {
                return Some(Split::If(args[1]));
            }
            if matchers && let Some(mi) = self.m.info().matchers.get(&c) {
                let start = mi.num_params as usize + 1;
                let end = start + mi.num_discrs as usize;
                let arity = end + mi.alt_num_params.len();
                if args.len() >= arity && args[start..end].iter().all(|&d| self.m.st_ref().ex.lbr(d) == 0) {
                    let app = self.m.st().apps(f, &args[..arity]);
                    if !excluded.iter().any(|&other| self.alpha_eq(app, other)) {
                        return Some(Split::Match(app));
                    }
                }
            }
        }
        if self.m.st_ref().ex.lbr(e) == 0 && self.m.is_proof(e) {
            return None;
        }
        let mut visit = |me: &mut Self, x| me.split_candidate(x, matchers, excluded, seen);
        match self.m.st_ref().get(e) {
            E::App(..) => {
                // FindSplitImpl.visitApp? searches explicit, non-proof arguments before the head.
                let info = (self.m.st_ref().ex.lbr(f) == 0).then(|| self.m.fun_info(f, args.len()));
                for (i, arg) in args.into_iter().enumerate() {
                    if info.as_ref().and_then(|ps| ps.get(i)).is_some_and(|p| !p.bi.is_explicit() || p.is_prop) {
                        continue;
                    }
                    if let Some(found) = visit(self, arg) {
                        return Some(found);
                    }
                }
                visit(self, f)
            }
            E::Pi(_, _, t, b) | E::Let(_, _, t, b, _) => visit(self, t).or_else(|| visit(self, b)),
            E::Lam(_, _, _, b) | E::Proj(_, _, b) | E::MData(_, b) => visit(self, b),
            _ => None,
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
