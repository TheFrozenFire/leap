//! `split` on an `if` (Lean's `Elab/Tactic/Split.lean` and `Meta/Tactic/SplitIf.lean`): cases on
//! the condition of the first `if` in the target or a hypothesis, each case's `if`s on that
//! condition reduced by `if_pos`/`if_neg`/`dif_pos`/`dif_neg`.
use super::Elab;
use super::simp::{SRes, SimpCfg, SimpCtx, Step, UnfoldPre};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The first splittable application in `e`.
pub(super) enum Split {
    If { cond: Expr, inst: Expr },
    /// A matcher application.
    Match(Expr),
}

impl<C: Core> Elab<C> {
    /// `byCasesDec`'s goal tags: the goal's tag with `isTrue` and with `isFalse`.
    pub(super) fn by_cases_dec_tags(&mut self, g: u32) -> (Name, Name) {
        let tag = self.m.mdecl(g).user_name;
        (self.m.st().names.str(tag, "isTrue"), self.m.st().names.str(tag, "isFalse"))
    }

    pub(super) fn find_ite_cond(&mut self, e: Expr) -> R<Option<Expr>> {
        Ok(match self.find_split_kind(e, false, &[])? {
            Some(Split::If { cond, .. }) => Some(cond),
            Some(Split::Match(_)) => unreachable!(),
            None => None,
        })
    }

    /// `split (at h)?`.
    pub(super) fn tac_split(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return err("split: a term to split is not supported");
        }
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let hyp = match self.expand_location(&stx.arg(2)) {
            super::location::Location::Targets(hs, true) if hs.is_empty() => None,
            super::location::Location::Targets(hs, false) if hs.len() == 1 => {
                let Some(n) = hs[0].ident_name() else { return err("split at: hypothesis expected") };
                if self.resolve_local(n).is_none() {
                    return err("split at: unknown hypothesis");
                }
                Some(n)
            }
            // `at *` (`Location.wildcard`): the first non-dependent propositional hypothesis that splits, else
            // the target.
            super::location::Location::Wildcard => self.split_wildcard_hyp(g)?,
            _ => return err("split: one hypothesis or the target expected"),
        };
        let gs = if let Some(n) = hyp {
            let (x, _) = self.resolve_local(n).unwrap();
            let x = self.m.fvar_id(x);
            let ty = self.m.fdecl(x).ty;
            match self.find_split(ty)? {
                Some(Split::If { cond, inst }) => self.split_if_at(g, Some(n), cond, inst, false)?,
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
        self.split_target_with(g, false)
    }

    pub(super) fn split_target_with(&mut self, g: u32, use_new_semantics: bool) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let mut excluded = Vec::new();
        while let Some(candidate) = self.find_split_kind(target, true, &excluded)? {
            match candidate {
                Split::If { cond, inst } => return self.split_if_at(g, None, cond, inst, use_new_semantics).map(Some),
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

    fn split_if_at(&mut self, g: u32, hyp: Option<Name>, cond: Expr, inst: Expr, use_new_semantics: bool) -> R<Goals> {
        let h = self.m.n("h");
        let h = self.inaccessible(h);
        let tags = self.by_cases_dec_tags(g);
        let (gp, gn) = self.by_cases_dec(g, cond, inst, h, tags)?;
        let mut out = Vec::new();
        let mut changed = false;
        for sg in [gp, gn] {
            let mut gs: Goals = vec![sg];
            gs[0] = self.simp_if_goal(sg, hyp, false, use_new_semantics)?;
            changed |= gs[0] != sg;
            out.extend(gs);
        }
        if !changed {
            return err("split: failed to simplify the target using the new hypotheses");
        }
        Ok(out)
    }

    /// The hypothesis `split at *` splits: the first of `getNondepPropHyps` with an `if` or a `match` to split,
    /// named by its user name.
    fn split_wildcard_hyp(&mut self, g: u32) -> R<Option<crate::name::Name>> {
        for x in self.nondep_prop_hyps(g)? {
            let n = self.m.local_name(self.m.mdecl(g).lctx, x);
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            if self.find_split(t)?.is_some() && self.resolve_local(n).is_some_and(|(e, _)| self.m.fvar_id(e) == x) {
                return Ok(Some(n));
            }
        }
        Ok(None)
    }

    /// Lean's `findSplit?` prefers a split inside the condition of a candidate conditional.
    pub(super) fn find_split(&mut self, e: Expr) -> R<Option<Split>> {
        self.find_split_kind(e, true, &[])
    }

    fn find_split_kind(&mut self, e: Expr, matchers: bool, excluded: &[Expr]) -> R<Option<Split>> {
        let e = self.m.instantiate_mvars(e);
        Ok(match self.split_candidate(e, matchers, excluded, &mut Default::default())? {
            Some(candidate @ Split::If { cond, .. }) => self.find_split_kind(cond, matchers, excluded)?.or(Some(candidate)),
            found => found,
        })
    }

    fn split_candidate(&mut self, e: Expr, matchers: bool, excluded: &[Expr], seen: &mut rustc_hash::FxHashSet<Expr>) -> R<Option<Split>> {
        if !seen.insert(e) {
            return Ok(None);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(c) = self.m.st_ref().const_name(f) {
            if (c == self.m.k().ite || c == self.m.k().dite) && args.len() >= 5 && self.m.st_ref().ex.lbr(args[1]) == 0 {
                return Ok(Some(Split::If { cond: args[1], inst: args[2] }));
            }
            if matchers && let Some(mi) = self.m.info().matchers.get(&c) {
                let start = mi.num_params as usize + 1;
                let end = start + mi.num_discrs as usize;
                let arity = end + mi.alt_num_params.len();
                if args.len() >= arity && args[start..end].iter().all(|&d| self.m.st_ref().ex.lbr(d) == 0) {
                    let app = self.m.st().apps(f, &args[..arity]);
                    if !excluded.iter().any(|&other| self.alpha_eq(app, other)) {
                        return Ok(Some(Split::Match(app)));
                    }
                }
            }
        }
        if self.m.st_ref().ex.lbr(e) == 0 && self.m.is_proof(e)? {
            return Ok(None);
        }
        let mut visit = |me: &mut Self, x| me.split_candidate(x, matchers, excluded, seen);
        match self.m.st_ref().get(e) {
            E::App(..) => {
                // FindSplitImpl.visitApp? searches explicit, non-proof arguments before the head.
                let info = if self.m.st_ref().ex.lbr(f) == 0 { Some(self.m.fun_info(f, args.len())?) } else { None };
                for (i, arg) in args.into_iter().enumerate() {
                    if info.as_ref().and_then(|ps| ps.get(i)).is_some_and(|p| !p.bi.is_explicit() || p.is_prop) {
                        continue;
                    }
                    if let Some(found) = visit(self, arg)? {
                        return Ok(Some(found));
                    }
                }
                visit(self, f)
            }
            E::Pi(_, _, t, b) | E::Let(_, _, t, b, _) => match visit(self, t)? {
                Some(found) => Ok(Some(found)),
                None => visit(self, b),
            },
            E::Lam(_, _, _, b) | E::Proj(_, _, b) | E::MData(_, b) => visit(self, b),
            _ => Ok(None),
        }
    }

    /// Simplify the selected conditional using the hypotheses present before entering the target.
    pub(super) fn simp_if_goal(&mut self, g: u32, hyp: Option<Name>, use_decide: bool, use_new_semantics: bool) -> R<u32> {
        self.goal_type(g);
        let cfg = SimpCfg { dsimp: false, fail_if_unchanged: false, let_to_have: true, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.may_close_goal = false;
        ctx.split_disch = Some((self.m.ctx_fvars(self.m.lctx()), false));
        if use_new_semantics || self.scope_option("backward.split").as_deref() == Some("false") {
            ctx.unfold_pre = Some(UnfoldPre::Conditionals { use_decide });
        } else {
            for c in ["ite_eq_left", "ite_eq_right", "dite_eq_left", "dite_eq_right"] {
                let c = self.m.n(c);
                self.add_local_thm_pub(&mut ctx, c)?;
            }
        }
        let next = if let Some(n) = hyp {
            let Some((x, _)) = self.resolve_local(n) else { return err("split at: the hypothesis is gone") };
            let x = self.m.fvar_id(x);
            self.simp_hyp_open(&mut ctx, g, x)?
        } else {
            self.simp_target(&mut ctx, g)?
        };
        Ok(next.expect("simpIf keeps its goal open"))
    }

    /// Lean's SplitIf.reduceIte' and reduceDIte'. If the truth value is unknown, recurse
    /// only into the condition. The branches of a dependent conditional are transported.
    pub(super) fn split_conditional_pre(&mut self, ctx: &mut SimpCtx, e: Expr, use_decide: bool) -> R<Step> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(n, us) = self.m.st_ref().get(f) else { return Ok(Step::Continue(None)) };
        let dependent = n == self.m.k().dite;
        if !dependent && n != self.m.k().ite { return Ok(Step::Continue(None)); }
        let [alpha, cond, inst, yes, no] = args[..] else { return Ok(Step::Continue(None)) };
        let u = self.m.st_ref().lv.list_get(us)[0];
        let neg = self.mk_const_app("Not", &[], &[cond]);
        for (prop, branch, lemma) in [
            (cond, yes, if dependent { "dite_eq_left" } else { "ite_eq_left" }),
            (neg, no, if dependent { "dite_eq_right" } else { "ite_eq_right" }),
        ] {
            if let Some(h) = self.discharge_split_cond(ctx, prop, use_decide)? {
                let expr = if dependent { self.m.st().beta(branch, &[h]) } else { branch };
                let proof = self.mk_const_app(lemma, &[u], &[cond, inst, h, alpha, yes, no]);
                return Ok(Step::Done(SRes { expr, proof: Some(proof) }));
            }
        }
        let r = self.simp(ctx, cond)?;
        let new_cond = r.expr;
        if new_cond == cond { return Ok(Step::Done(SRes::same(e))); }
        let dec = self.mk_const_app("Decidable", &[], &[new_cond]);
        let Some(new_inst) = self.m.synth_instance(dec)? else { return Ok(Step::Done(SRes::same(e))) };
        let h = self.get_proof(r)?;
        let (lemma, new_yes, new_no) = if dependent {
            let new_neg = self.mk_const_app("Not", &[], &[new_cond]);
            let mut transport = |branch, domain, cast| {
                let name = match self.m.st_ref().get(branch) {
                    E::Lam(name, ..) => name,
                    _ => { let h = self.m.n("h"); self.inaccessible(h) }
                };
                let b = self.m.st().bvar(0);
                let arg = self.mk_const_app(cast, &[], &[cond, new_cond, h, b]);
                let body = self.m.st().beta(branch, &[arg]);
                self.m.st().lam(name, crate::expr::BI::Default, domain, body)
            };
            ("dite_cond_congr", transport(yes, new_cond, "Eq.mpr_prop"), transport(no, new_neg, "Eq.mpr_not"))
        } else {
            ("ite_cond_congr", yes, no)
        };
        let expr = self.m.st().apps(f, &[alpha, new_cond, new_inst, new_yes, new_no]);
        let proof = self.mk_const_app(lemma, &[u], &[alpha, cond, new_cond, inst, new_inst, yes, no, h]);
        Ok(Step::Done(SRes { expr, proof: Some(proof) }))
    }

    fn discharge_split_cond(&mut self, ctx: &mut SimpCtx, prop: Expr, use_decide: bool) -> R<Option<Expr>> {
        let prop = self.m.instantiate_mvars(prop);
        if use_decide && !self.m.st_ref().has_fvar(prop) && !self.m.st_ref().has_mvar(prop) {
            let dec = self.mk_const_app("Decidable", &[], &[prop]);
            let Some(inst) = self.m.synth_instance(dec)? else { return err("failed to synthesize Decidable instance") };
            let d = self.mk_const_app("Decidable.decide", &[], &[prop, inst]);
            let value = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(d))?;
            let tr = self.mk_const_app("Bool.true", &[], &[]);
            if value == tr {
                let rfl = self.mk_eq_refl(tr)?;
                return Ok(Some(self.mk_const_app("of_decide_eq_true", &[], &[prop, inst, rfl])));
            }
        }
        self.discharge_proof(ctx, prop)
    }
}
