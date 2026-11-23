//! The `conv` tactics (Lean's `Lean.Elab.Tactic.Conv`): a conversion goal `lhs = ?rhs` whose `lhs`
//! the conv tactics rewrite, its `?rhs` the converted expression. The LHS annotation marks
//! these equations for the goal printer and interpreted conv tactics.
use super::Elab;
use super::simp::SRes;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{Expr, E};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// Lean's `evalConv`: an `in` clause focuses the conversion with `pattern` before running its sequence.
    pub(super) fn tac_conv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let in_clause = stx.arg(2);
        let seq = stx.arg(4);
        let run = |me: &mut Self, gs: &mut Goals| -> R<()> {
            if in_clause.nargs() > 0 {
                let kind = me.m.n("Lean.Parser.Tactic.Conv.pattern");
                let pattern = Syntax::node(kind, vec![Syntax::atom("pattern"), in_clause.arg(1), in_clause.arg(2)]);
                me.eval_conv(&pattern, gs)?;
            }
            me.eval_conv(&seq, gs)
        };
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        if stx.arg(1).nargs() > 0 {
            let Some(n) = stx.arg(1).arg(1).ident_name() else { return err("conv at: hypothesis expected") };
            let Some((x, _)) = self.resolve_local(n) else { return err("conv at: unknown hypothesis") };
            let x = self.m.fvar_id(x);
            let xty = self.m.fdecl(x).ty;
            let xty = self.m.instantiate_mvars(xty);
            let (t_new, prf) = self.conv_convert(xty, run)?;
            return self.replace_hyp_eq(g, x, t_new, prf, Vec::new(), goals).map(|_| ());
        }
        let (t_new, prf) = self.conv_convert(target, run)?;
        self.replace_target_eq(g, target, t_new, prf, Vec::new(), goals)?;
        // `try with_reducible rfl`.
        let _ = self.backtracking(goals, |me, gs| me.with_transparency(T::Reducible, |me| me.tac_rfl(gs)));
        Ok(())
    }

    fn with_transparency<A>(&mut self, t: T, f: impl FnOnce(&mut Self) -> R<A>) -> R<A> {
        let old = self.m.transparency();
        self.m.set_transparency(t);
        let r = f(self);
        self.m.set_transparency(old);
        r
    }

    /// Lean's `mkLHSGoalRaw`: mark the equality as a conversion goal.
    fn conv_eq(&mut self, lhs: Expr, rhs: Expr) -> R<Expr> {
        let eq = self.mk_eq(lhs, rhs)?;
        let kind = self.m.n("_lhsGoal");
        Ok(self.mk_annotation(kind, eq))
    }

    /// Lean's `mkConvGoalFor`: `?rhs` and the goal `?g : lhs = ?rhs`.
    fn conv_goal_for(&mut self, lhs: Expr) -> R<(Expr, Expr)> {
        let ty = self.m.infer(lhs)?;
        let rhs = self.m.new_mvar(ty, MKind::Natural);
        let eq = self.conv_eq(lhs, rhs)?;
        let g = self.m.new_mvar(eq, MKind::SyntheticOpaque);
        Ok((rhs, g))
    }

    /// The sides of the conversion goal `g`, in its context.
    fn conv_sides(&mut self, g: u32) -> R<(Expr, Expr)> {
        let t = self.goal_type(g);
        let t = self.cleanup_annotations(t);
        let Some((_, lhs, rhs)) = self.match_eq(t) else { return err("conv: invalid conv goal") };
        Ok((self.m.instantiate_mvars(lhs), rhs))
    }

    /// Lean's `Conv.convert`: `run` on the goal `lhs = ?rhs`, whose remaining goals must close by
    /// reflexivity; the instantiated `?rhs` and proof.
    fn conv_convert(&mut self, lhs: Expr, run: impl FnOnce(&mut Self, &mut Goals) -> R<()>) -> R<(Expr, Expr)> {
        let lctx = self.m.lctx();
        let (rhs, g) = self.conv_goal_for(lhs)?;
        let mut gs = vec![self.mvar_id(g)];
        run(self, &mut gs)?;
        // `mvarId.refl <|> mvarId.inferInstance <|> pure ()` on each goal left.
        for h in gs.clone() {
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| me.tac_rfl(gs));
            }
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| {
                    let ty = me.enter_goal(gs[0]);
                    let Some(v) = me.m.synth_instance(ty)? else { return err("conv: failed to synthesize") };
                    let mv = me.m.st().mvar(gs[0]);
                    if !me.m.is_def_eq(mv, v)? {
                        return err("conv: failed to synthesize");
                    }
                    Ok(())
                });
            }
        }
        self.prune(&mut gs);
        self.m.set_lctx(lctx);
        if !gs.is_empty() {
            use crate::meta::msg_data::MsgData;
            return self.throw_msg(crate::md!["Tactic `conv` failed: There are unsolved goals\n", MsgData::goals(&gs)]);
        }
        Ok((self.m.instantiate_mvars(rhs), self.m.instantiate_mvars(g)))
    }

    /// Lean's `updateLhs`: `⊢ lhs = rhs` becomes `⊢ lhs' = rhs` by `h : lhs = lhs'`.
    fn conv_update_lhs(&mut self, lhs2: Expr, h: Expr, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (_, rhs) = self.conv_sides(g)?;
        let eq = self.conv_eq(lhs2, rhs)?;
        let ng = self.new_goal_of(g, eq);
        let v = self.mk_eq_trans(h, ng)?;
        self.m.assign(g, v);
        goals[0] = self.mvar_id(ng);
        Ok(())
    }

    /// Lean's `changeLhs`: `lhs` replaced by the definitionally equal `lhs'`.
    fn conv_change_lhs(&mut self, lhs2: Expr, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (_, rhs) = self.conv_sides(g)?;
        let eq = self.conv_eq(lhs2, rhs)?;
        let ng = self.new_goal_of(g, eq);
        self.m.assign(g, ng);
        goals[0] = self.mvar_id(ng);
        Ok(())
    }

    /// Lean's `applySimpResult`.
    fn conv_apply_simp(&mut self, r: SRes, goals: &mut Goals) -> R<()> {
        match r.proof {
            None => self.conv_change_lhs(r.expr, goals),
            Some(h) => self.conv_update_lhs(r.expr, h, goals),
        }
    }

    /// The main goal closed by `conv` items `items` (every other one a separator), then
    /// `all_goals (try with_reducible rfl)` (Lean's `evalConvSeqBracketed` with `closeUsingOrAdmit`).
    fn conv_close(&mut self, items: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        for (i, c) in items.args().iter().enumerate() {
            if i % 2 == 0 {
                self.eval_conv(c, &mut inner)?;
            }
        }
        for h in inner.clone() {
            if !self.m.is_assigned(h) {
                let mut one = vec![h];
                let _ = self.backtracking(&mut one, |me, gs| me.with_transparency(T::Reducible, |me| me.tac_rfl(gs)));
            }
        }
        self.prune(&mut inner);
        if !inner.is_empty() {
            return err("conv: unsolved goals");
        }
        goals.remove(0);
        Ok(())
    }

    /// A conv tactic or sequence.
    fn eval_conv(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if let Some(&g) = goals.iter().find(|&&g| !self.m.is_assigned(g)) {
            self.enter_goal(g);
        }
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.conv_seq {
            return self.eval_conv(&stx.arg(0), goals);
        }
        if k == kk.conv_seq1_indented {
            for (i, c) in stx.arg(0).args().iter().enumerate() {
                if i % 2 == 0 {
                    self.eval_conv(c, goals)?;
                }
            }
            return Ok(());
        }
        if k == kk.conv_seq_bracketed {
            return self.conv_close(&stx.arg(1), goals);
        }
        if k == kk.conv_nested {
            return self.conv_close(&stx.arg(0).arg(1), goals);
        }
        if k == kk.conv_paren {
            return self.eval_conv(&stx.arg(1), goals);
        }
        if k == kk.conv_skip {
            return Ok(());
        }
        if k == kk.conv_lhs {
            return self.conv_arg(-2, false, goals);
        }
        if k == kk.conv_rhs {
            return self.conv_arg(-1, false, goals);
        }
        if k == kk.conv_arg {
            return self.conv_arg_stx(&stx.arg(1), goals);
        }
        if k == kk.conv_enter {
            for (i, a) in stx.arg(2).args().iter().enumerate() {
                if i % 2 == 0 {
                    let a = a.arg(0);
                    if a.kind() == self.k.conv_arg_arg {
                        self.conv_arg_stx(&a, goals)?;
                    } else if a.kind() == self.k.binder_ident {
                        self.conv_ext(a.arg(0).ident_name(), goals)?;
                    } else {
                        return err("conv enter: pattern steps are not supported");
                    }
                }
            }
            return Ok(());
        }
        if k == kk.conv_ext {
            if stx.arg(1).nargs() == 0 {
                return self.conv_ext(None, goals);
            }
            for id in stx.arg(1).args() {
                self.conv_ext(id.arg(0).ident_name(), goals)?;
            }
            return Ok(());
        }
        if k == kk.conv_congr {
            return self.conv_congr_tac(goals);
        }
        if k == kk.conv_rewrite || k == kk.conv_rw || k == kk.conv_erw {
            let erw = k == kk.conv_erw;
            let mut cfg = self.rw_config(&stx.arg(1), goals)?;
            if erw { cfg.transparency = T::Default; }
            return self.with_rw_rules(stx, &stx.arg(2), goals, |me, rule, symm, gs| {
                let g = me.main_goal(gs)?;
                let (lhs, _) = me.conv_sides(g)?;
                let (lhs2, prf, new) = me.with_synthesize(|el| el.elab_rewrite(g, lhs, rule, symm, &cfg))?;
                let new = me.finish_rewrite_goals(new);
                me.conv_update_lhs(lhs2, prf, gs)?;
                gs.splice(1..1, new);
                Ok(())
            });
        }
        if k == kk.conv_unfold {
            for id in stx.arg(1).args() {
                self.with_ref(id, |el| {
                    let goal = el.main_goal(goals)?;
                    let (lhs, _) = el.conv_sides(goal)?;
                    let (_, mut ctx) = el.unfold_subject(id, None)?;
                    let result = el.simp_main(&mut ctx, lhs)?;
                    el.conv_apply_simp(result, goals)
                })?;
            }
            return Ok(());
        }
        if k == kk.conv_simp {
            let g = self.main_goal(goals)?;
            let only = stx.arg(3).nargs() > 0;
            let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), super::simp_args::SimpKind::Simp, goals)?;
            ctx.disch = Self::discharger(&stx.arg(2));
            let (lhs, _) = self.conv_sides(g)?;
            let r = self.simp_main(&mut ctx, lhs)?;
            return self.conv_apply_simp(r, goals);
        }
        if k == kk.conv_change {
            return self.with_ref(stx, |me| {
                let g = me.main_goal(goals)?;
                let (lhs, _) = me.conv_sides(g)?;
                let mark = me.m.num_mvars() as u32;
                let lhs = me.elab_change(&stx.arg(1), lhs, crate::meta::LeanThrow::ChangeDefEq)?;
                let pending = me.fresh_term_mvars(lhs, mark);
                me.log_unassigned_and_abort(&pending)?;
                me.conv_change_lhs(lhs, goals)
            });
        }
        if k == kk.conv_whnf {
            let g = self.main_goal(goals)?;
            let (lhs, _) = self.conv_sides(g)?;
            let lhs2 = self.m.whnf(lhs);
            return self.conv_change_lhs(lhs2, goals);
        }
        if k == kk.conv_nested_tactic || k == kk.conv_nested_tactic_core {
            let g = self.main_goal(goals)?;
            let mut inner = vec![g];
            self.eval_tactic(&stx.arg(2), &mut inner)?;
            goals.splice(0..1, inner);
            return Ok(());
        }
        if k == kk.conv_conv_seq {
            let g = self.main_goal(goals)?;
            let (lhs, _) = self.conv_sides(g)?;
            let seq = stx.arg(2);
            let (lhs2, prf) = self.conv_convert(lhs, |me, gs| me.eval_conv(&seq, gs))?;
            return self.conv_update_lhs(lhs2, prf, goals);
        }
        // A conv tactic written in Lean (Mathlib's conv `norm_num`, …) runs on the meta layer.
        // `expandEval`: the module's own tactic macros are the latest of their kinds.
        if let Some(x) = self.module_macro_expand(stx) {
            return self.eval_tactic(&x, goals);
        }
        if let Some(r) = self.lean_meta_tactic(stx, goals) {
            return r;
        }
        let msg = format!("Tactic `{}` has not been implemented", self.m.st_ref().names.display(k));
        self.with_ref(stx, |_| err(msg))
    }

    /// Lean's `extCore`: enter a function, forall, or let body.
    fn conv_ext(&mut self, name: Option<Name>, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if let E::Pi(n, bi, d, b) = self.m.st_ref().get(lhs) {
            let saved = self.m.lctx();
            let r = (|| {
                let p = self.m.st().lam(n, bi, d, b);
                let n = self.intro_name(name, n);
                let a = self.m.push_local(n, d, None, bi, false);
                let pa = self.m.st().instantiate1(b, a);
                let (qa, ng) = self.conv_goal_for(pa)?;
                let q = self.m.mk_lambda(&[a], qa)?;
                let h = self.m.mk_lambda(&[a], ng)?;
                let rhs2 = self.m.mk_forall(&[a], qa)?;
                let u = self.m.get_level(d)?;
                let proof = self.mk_const_app("forall_congr", &[u], &[d, p, q, h]);
                self.conv_resolve(g, rhs, SRes { expr: rhs2, proof: Some(proof) }, vec![ng], goals)
            })();
            self.m.set_lctx(saved);
            return r;
        }
        if let E::Let(n, d, v, b, _) = self.m.st_ref().get(lhs) {
            let saved = self.m.lctx();
            let r = (|| {
                let bi = crate::expr::BI::Default;
                let f = self.m.st().lam(n, bi, d, b);
                let a = self.m.push_local(n, d, None, bi, false);
                let body = self.m.st().instantiate1(b, a);
                let ty = self.m.infer(body)?;
                let beta = self.m.mk_lambda(&[a], ty)?;
                let rb = self.m.new_mvar(ty, MKind::Natural);
                let f2 = self.m.mk_lambda(&[a], rb)?;
                let E::Lam(_, _, _, rb) = self.m.st_ref().get(f2) else { unreachable!() };
                let rhs2 = self.m.st().mk(E::Let(n, d, v, rb, false));
                if !self.m.is_def_eq(rhs, rhs2)? {
                    return err("conv ext: failed to resolve the let body");
                }
                self.m.set_lctx(saved.clone());
                let a = self.m.push_local(n, d, None, bi, false);
                let lb = self.m.st().instantiate1(b, a);
                let rb = self.m.st().instantiate1(rb, a);
                let eq = self.conv_eq(lb, rb)?;
                let ng = self.new_goal_of(g, eq);
                let h = self.m.mk_lambda(&[a], ng)?;
                let u = self.m.get_level(d)?;
                let ty = self.m.infer(lb)?;
                let w = self.m.get_level(ty)?;
                let proof = self.mk_const_app("let_body_congr", &[u, w], &[d, beta, f, f2, v, h]);
                self.m.assign(g, proof);
                goals[0] = self.mvar_id(ng);
                Ok(())
            })();
            self.m.set_lctx(saved);
            return r;
        }
        let ty = self.m.infer(lhs)?;
        let ty = self.m.whnf(ty);
        if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
            return err("conv ext: function or arrow expected");
        }
        let funext = self.m.n("funext");
        let mut inner = vec![g];
        self.apply_const_pub(funext, &mut inner)?;
        if inner.len() != 1 {
            return err("conv ext: unexpected funext goals");
        }
        inner[0] = self.intro1(inner[0], name)?;
        goals.splice(0..1, inner);
        Ok(())
    }

    /// `arg @? -? i`.
    fn conv_arg_stx(&mut self, a: &Syntax, goals: &mut Goals) -> R<()> {
        let explicit = a.arg(0).nargs() > 0;
        let neg = a.arg(1).nargs() > 0;
        let Some(i) = a.arg(2).arg(0).atom_val().and_then(|n| n.parse::<i64>().ok()) else { return err("conv arg: index expected") };
        let i = if neg { -i } else { i };
        if i == 0 {
            return err("conv: `arg 0` is not supported");
        }
        self.conv_arg(i, explicit, goals)
    }

    /// Lean's `congrArgN`: select a forall's domain or codomain, or an application's
    /// `i`-th argument (explicit ones unless `explicit`), counted from the end when negative.
    fn conv_arg(&mut self, i: i64, explicit: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if let E::Pi(n, bi, d, b) = self.m.st_ref().get(lhs) {
            let binder = crate::expr::BI::Default;
            let (proof, next) = match i {
                1 | -2 => {
                    let (d2, next) = self.conv_goal_for(d)?;
                    if !self.m.st_ref().has_loose_bvar(b, 0) {
                        let refl = self.mk_eq_refl(b)?;
                        let proof = self.mk_app_m("implies_congr", &[next, refl])?;
                        let expr = self.m.st().pi(n, bi, d2, b);
                        return self.conv_resolve(g, rhs, SRes { expr, proof: Some(proof) }, vec![next], goals);
                    }
                    if !self.m.is_prop(d) || !self.m.is_prop(lhs) {
                        return err("conv arg: cannot select domain");
                    }
                    let pred = self.m.st().lam(n, binder, d, b);
                    (self.mk_app_m("forall_prop_congr_dom", &[next, pred])?, next)
                }
                2 | -1 => {
                    let saved = self.m.lctx();
                    let r: R<_> = (|| {
                        let name = self.intro_name(None, n);
                        let a = self.m.push_local(name, d, None, binder, false);
                        let qa = self.m.st().instantiate1(b, a);
                        let (qb, next) = self.conv_goal_for(qa)?;
                        let p = self.m.st().lam(n, binder, d, b);
                        let q = self.m.mk_lambda(&[a], qb)?;
                        let h = self.m.mk_lambda(&[a], next)?;
                        let u = self.m.get_level(d)?;
                        let v = self.m.get_level(qa)?;
                        Ok((self.mk_const_app("pi_congr", &[u, v], &[d, p, q, h]), next))
                    })();
                    self.m.set_lctx(saved);
                    r?
                }
                _ => return err("conv arg: index out of bounds for pi type"),
            };
            let ty = self.m.infer(proof)?;
            let Some((_, _, expr)) = self.match_eq(ty) else { return err("conv arg: expected congruence equality") };
            return self.conv_resolve(g, rhs, SRes { expr, proof: Some(proof) }, vec![next], goals);
        }
        if !matches!(self.m.st_ref().get(lhs), E::App(..)) {
            return err("conv arg: application expected");
        }
        let (f, xs) = self.m.st_ref().app_args(lhs);
        let idxs: Vec<usize> = if explicit {
            (0..xs.len()).collect()
        } else {
            let mut ft = self.m.infer(f)?;
            let mut out = Vec::new();
            for (k, &x) in xs.iter().enumerate() {
                if !matches!(self.m.st_ref().get(ft), E::Pi(..)) {
                    ft = self.with_transparency(T::All, |me| Ok(me.m.whnf(ft)))?;
                }
                let E::Pi(_, bi, _, b) = self.m.st_ref().get(ft) else { return err("conv arg: function expected") };
                if bi == crate::expr::BI::Default {
                    out.push(k);
                }
                ft = self.m.st().instantiate1(b, x);
            }
            out
        };
        let n = idxs.len() as i64;
        let j = if i > 0 { i - 1 } else { i + n };
        if j < 0 || j >= n {
            return err("conv arg: index out of bounds");
        }
        let idx = idxs[j as usize];
        let f2 = self.m.st().apps(f, &xs[..idx]);
        let tag = self.m.mdecl(g).user_name;
        let (r, new) = self.conv_congr(f2, &xs[idx..], true, tag)?;
        self.conv_resolve(g, rhs, r, new, goals)
    }

    /// Lean's conv `congr` on an application: a conversion goal for each explicit argument.
    fn conv_congr_tac(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let (lhs, rhs) = self.conv_sides(g)?;
        let lhs = self.cleanup_annotations(lhs);
        if !matches!(self.m.st_ref().get(lhs), E::App(..)) {
            return err("conv congr: application expected");
        }
        let (f, xs) = self.m.st_ref().app_args(lhs);
        let tag = self.m.mdecl(g).user_name;
        let (r, new) = self.conv_congr(f, &xs, false, tag)?;
        self.conv_resolve(g, rhs, r, new, goals)
    }

    /// Lean's `resolveRhsFromProof`, then `g` proved by the congruence step `r` and replaced by the
    /// goals `new`.
    fn conv_resolve(&mut self, g: u32, rhs: Expr, r: SRes, new: Vec<Expr>, goals: &mut Goals) -> R<()> {
        if !self.m.is_def_eq(rhs, r.expr)? {
            return err("conv: failed to resolve the right-hand side");
        }
        let prf = self.get_proof(r)?;
        self.m.assign(g, prf);
        let new: Vec<u32> = new.into_iter().map(|h| self.mvar_id(h)).collect();
        goals.splice(0..1, new);
        Ok(())
    }
}
