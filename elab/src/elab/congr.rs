//! `congr` (Lean's `Meta/Tactic/Congr.lean`): congruence applied to a depth, the new goals closed
//! by reflexivity or an assumption where they can be.
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `congr n?` (`MVarId.congrN`, unbounded depth without `n`).
    pub(super) fn tac_congr(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let depth = if stx.arg(1).nargs() > 0 {
            stx.arg(1).arg(0).arg(0).atom_val().and_then(|n| n.parse().ok()).ok_or_else(|| crate::meta::Ex::Error("congr: depth expected".into()))?
        } else {
            1_000_000
        };
        let g = self.main_goal_pub(goals)?;
        let mut out = Vec::new();
        self.congr_go(depth, g, &mut out)?;
        goals.splice(0..1, out);
        Ok(())
    }

    /// `congrN.go`: `congrPre` at reducible transparency, then a congruence step on what is left.
    fn congr_go(&mut self, n: u32, g: u32, out: &mut Goals) -> R<()> {
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let pre = self.congr_pre(g);
        self.m.set_transparency(old);
        let Some(g) = pre? else { return Ok(()) };
        if n == 0 {
            return self.congr_post(g, out);
        }
        let s = self.save_elab();
        match self.congr_core(g) {
            Ok(gs) => {
                for g in gs {
                    self.congr_go(n - 1, g, out)?;
                }
                Ok(())
            }
            Err(_) => {
                self.restore_elab(&s);
                self.congr_post(g, out)
            }
        }
    }

    /// `congrN.post`: `congrPre` again at the ambient transparency unless that is reducible.
    fn congr_post(&mut self, g: u32, out: &mut Goals) -> R<()> {
        if self.m.transparency() != T::Reducible {
            if let Some(g) = self.congr_pre(g)? {
                out.push(g);
            }
        } else {
            out.push(g);
        }
        Ok(())
    }

    /// `congrPre`: `HEq` between terms of one type made an equation (`heqOfEq`), then the goal
    /// closed by `Eq.refl`, `HEq.refl` or an assumption, else returned.
    fn congr_pre(&mut self, g: u32) -> R<Option<u32>> {
        let g = self.heq_of_eq(g)?;
        let t = self.goal_type(g);
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c));
        let s = self.m.save();
        match (head.as_deref(), args.len()) {
            (Some("Eq"), 3) if self.m.is_def_eq(args[1], args[2])? => {
                let r = self.mk_eq_refl(args[1])?;
                self.m.assign(g, r);
                return Ok(None);
            }
            (Some("HEq"), 4) if self.m.is_def_eq(args[0], args[2])? && self.m.is_def_eq(args[1], args[3])? => {
                let u = self.m.get_level(args[0])?;
                let r = self.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]);
                self.m.assign(g, r);
                return Ok(None);
            }
            _ => self.m.restore(s),
        }
        let mut gs = vec![g];
        if self.backtracking(&mut gs, |me, gs| me.tac_assumption_pub(gs)).is_ok() {
            return Ok(None);
        }
        Ok(Some(g))
    }

    /// Lean's `MVarId.eqOfHEq`: `eq_of_heq` applied to an equation `a = b`, the goal `HEq a b`; else `g`.
    fn eq_of_heq(&mut self, g: u32) -> R<u32> {
        let t = self.goal_type(g);
        let Some((a, l, r)) = self.match_eq(t) else { return Ok(g) };
        let u = self.m.get_level(a)?;
        let heq = self.mk_const_app("HEq", &[u], &[a, l, a, r]);
        let ng = self.m.new_mvar(heq, MKind::SyntheticOpaque);
        let v = self.mk_const_app("eq_of_heq", &[u], &[a, l, r, ng]);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// Lean's `MVarId.heqOfEq`: a goal `a ≍ b` with `a` and `b` of one type becomes `a = b`.
    pub(super) fn heq_of_eq(&mut self, g: u32) -> R<u32> {
        let t = self.goal_type(g);
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        if self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).as_deref() != Some("HEq") || args.len() != 4 {
            return Ok(g);
        }
        let s = self.m.save();
        if !self.m.is_def_eq(args[0], args[2])? {
            self.m.restore(s);
            return Ok(g);
        }
        let eq = self.mk_eq(args[1], args[3])?;
        let ng = self.m.new_mvar(eq, MKind::SyntheticOpaque);
        let u = self.m.get_level(args[0])?;
        let v = self.mk_const_app("heq_of_eq", &[u], &[args[0], args[1], args[3], ng]);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// `congrCore`: the congruence theorem of the left side's function, else `implies_congr`.
    fn congr_core(&mut self, g: u32) -> R<Goals> {
        let s = self.save_elab();
        if let Ok(Some(gs)) = self.congr_simp_goals(g) {
            return Ok(gs);
        }
        self.restore_elab(&s);
        if let Ok(Some(gs)) = self.hcongr_goals(g) {
            return Ok(gs);
        }
        self.restore_elab(&s);
        let ic = self.m.n("implies_congr");
        let c = self.const_fresh(ic);
        match self.apply_core(g, c) {
            Ok(gs) if gs.len() >= 2 => Ok(gs[..2].to_vec()),
            _ => {
                self.restore_elab(&s);
                err("congr: failed to apply congruence")
            }
        }
    }

    /// Lean's `MVarId.congr?`: apply the simplifier's congruence theorem at the arity of the left-hand side.
    fn congr_simp_goals(&mut self, g: u32) -> R<Option<Goals>> {
        let target = self.goal_type(g);
        let Some((_, lhs, _)) = self.match_eq(target) else { return Ok(None) };
        let lhs = self.cleanup_annotations(lhs);
        let (f, args) = self.m.st_ref().app_args(lhs);
        if args.is_empty() {
            return Ok(None);
        }
        let info = self.param_deps(f, args.len());
        let kinds = Self::congr_kinds(&info);
        let backs: Vec<_> = info.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let theorem = self.mk_congr_simp(f, &backs, &kinds, BI::Implicit);
        self.m.set_lctx(saved);
        let Some((ty, proof)) = theorem? else { return Ok(None) };
        self.apply_congr_thm(g, ty, proof).map(Some)
    }

    /// Assert the theorem before applying it, so unification uses its statement without reducing its proof.
    fn apply_congr_thm(&mut self, g: u32, ty: Expr, proof: Expr) -> R<Goals> {
        let name = self.macro_scoped("h_congr_thm");
        let g = self.assert_hyp(g, name, ty, proof)?;
        let (xs, g) = self.intro_n(g, 1, &[], false, true)?;
        let h = xs[0];
        let local = self.m.st().fvar(h);
        let cfg = crate::elab::tactic::ApplyConfig { synth_assigned_instances: false, ..Default::default() };
        let goals = self.apply_core_cfg(g, local, cfg, crate::meta::ApplySubject::Term)?;
        Ok(goals.into_iter().map(|g| self.try_clear(g, h)).collect())
    }

    /// Lean's `MVarId.hcongr?`: on `HEq (f xs) rhs`, the `hcongr` theorem of `f` at `xs`'s arity
    /// applied, its equations of the arguments the new goals. `None` when it does not apply.
    fn hcongr_goals(&mut self, g: u32) -> R<Option<Goals>> {
        let g = self.eq_of_heq(g)?;
        let t = self.goal_type(g);
        let t = self.m.whnf(t);
        let (h, args) = self.m.st_ref().app_args(t);
        if !self.m.st_ref().is_const_of(h, self.m.k().heq) || args.len() != 4 {
            return Ok(None);
        }
        let lhs = self.cleanup_annotations(args[1]);
        let (f, xs) = self.m.st_ref().app_args(lhs);
        if xs.is_empty() {
            return Ok(None);
        }
        let thm = self.mk_hcongr(f, xs.len())?;
        let ty = self.m.infer(thm)?;
        self.apply_congr_thm(g, ty, thm).map(Some)
    }

    /// `HEq a b`.
    fn mk_heq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let (at, bt) = (self.m.infer(a)?, self.m.infer(b)?);
        let u = self.m.get_level(at)?;
        Ok(self.mk_const_app("HEq", &[u], &[at, a, bt, b]))
    }

    /// Lean's `mkHCongrWithArity`: a proof of `∀ x₁ y₁ (e₁ : x₁ = y₁) …, HEq (f xs) (f ys)`, an
    /// equation `HEq x y` where the two types differ, by `Eq.ndrec` on each equation in turn.
    pub(super) fn mk_hcongr(&mut self, f: Expr, n: usize) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let ft = self.m.infer(f)?;
            let mut xs = Vec::new();
            let mut ys = Vec::new();
            let (mut tx, mut ty) = (ft, ft);
            for _ in 0..n {
                let (E::Pi(xn, _, xd, xb), E::Pi(_, _, yd, yb)) = (self.m.st_ref().get(tx), self.m.st_ref().get(ty)) else {
                    return err("hcongr: not enough arguments");
                };
                let x = self.m.push_local(xn, xd, None, BI::Default, false);
                let yn = self.m.st().names.str(xn, "'");
                let y = self.m.push_local(yn, yd, None, BI::Default, false);
                tx = self.m.st().instantiate1(xb, x);
                ty = self.m.st().instantiate1(yb, y);
                xs.push(x);
                ys.push(y);
            }
            let mut hs = Vec::new();
            for i in 0..n {
                let (xt, yt) = (self.m.infer(xs[i])?, self.m.infer(ys[i])?);
                let eq = if xt == yt { self.mk_eq(xs[i], ys[i])? } else { self.mk_heq(xs[i], ys[i])? };
                let en = self.m.n(&format!("e_{}", i + 1));
                let e = self.m.push_local(en, eq, None, BI::Default, false);
                hs.extend([xs[i], ys[i], e]);
            }
            let lhs = self.m.st().apps(f, &xs);
            let rhs = self.m.st().apps(f, &ys);
            let heq = self.mk_heq(lhs, rhs)?;
            let ty = self.m.mk_forall(&hs, heq)?;
            self.hcongr_proof(ty)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkHCongrWithArity.mkProof`: `Eq.refl`/`HEq.refl` at the end, else `fun a b e =>
    /// Eq.ndrec (motive := fun b => R a b) (proof of R a a) e'` with `e'` from `eq_of_heq` for an `HEq`.
    fn hcongr_proof(&mut self, ty: Expr) -> R<Expr> {
        let (h, args) = self.m.st_ref().app_args(ty);
        let (eq, heq) = (self.m.k().eq, self.m.k().heq);
        if self.m.st_ref().is_const_of(h, eq) && args.len() == 3 {
            return self.mk_eq_refl(args[1]);
        }
        if self.m.st_ref().is_const_of(h, heq) && args.len() == 4 {
            let u = self.m.get_level(args[0])?;
            return Ok(self.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]));
        }
        let E::Pi(an, _, ad, b1) = self.m.st_ref().get(ty) else { return err("hcongr: unexpected theorem type") };
        let saved = self.m.lctx();
        let r = (|| {
            let a = self.m.push_local(an, ad, None, BI::Default, false);
            let b1a = self.m.st().instantiate1(b1, a);
            let E::Pi(bn, _, bd, b2) = self.m.st_ref().get(b1a) else { return err("hcongr: unexpected theorem type") };
            let b = self.m.push_local(bn, bd, None, BI::Default, false);
            let motive_all = self.m.st().instantiate1(b2, b);
            let E::Pi(en, _, ed, rb) = self.m.st_ref().get(motive_all) else { return err("hcongr: unexpected theorem type") };
            let e = self.m.push_local(en, ed, None, BI::Default, false);
            let aa = self.m.st().instantiate1(b2, a);
            let E::Pi(_, _, _, raa) = self.m.st_ref().get(aa) else { return err("hcongr: unexpected theorem type") };
            let raa = self.m.st().instantiate1(raa, e);
            let minor = self.hcongr_proof(raa)?;
            let rab = self.m.st().instantiate1(rb, e);
            let mut major = e;
            let edt = self.m.whnf(ed);
            if self.m.st_ref().is_const_of(self.m.st_ref().app_fn(edt), heq) {
                let alpha = self.m.infer(a)?;
                let u = self.m.get_level(alpha)?;
                major = self.mk_const_app("eq_of_heq", &[u], &[alpha, a, b, e]);
            }
            let motive = self.m.mk_lambda(&[b], rab)?;
            let alpha = self.m.infer(a)?;
            let u2 = self.m.get_level(alpha)?;
            let u1 = self.m.get_level(rab)?;
            let rec = self.mk_const_app("Eq.ndrec", &[u1, u2], &[alpha, a, motive, minor, b, major]);
            self.m.mk_lambda(&[a, b, e], rec)
        })();
        self.m.set_lctx(saved);
        r
    }
}
