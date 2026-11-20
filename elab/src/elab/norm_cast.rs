//! The `norm_cast` family (Lean's `Lean.Elab.Tactic.NormCast`): `derive` moves casts toward the
//! root and eliminates them in three simp passes over `norm_cast`'s simp sets; `exact_mod_cast`
//! and `norm_cast` are built on it, `push_cast` is simp with the `push_cast` set.
use super::{Elab, Postpone};
use super::simp::{NormCastStep, SRes, SimpCfg, SimpCtx, Step};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    fn norm_cast_set(&mut self, s: &str) -> Name {
        self.m.n(&format!("Lean.Meta.NormCast.normCastExt.{s}"))
    }

    /// Lean's `NormCast.derive` with the default `NormCastConfig` (no beta, eta, projection, iota or
    /// zeta reduction): numerals to casts of `ℕ` numerals, then casts moved up and eliminated, then
    /// squashed.
    pub(super) fn norm_cast_derive(&mut self, e: Expr) -> R<SRes> {
        let e = self.m.instantiate_mvars(e);
        let cfg = SimpCfg { zeta_unused: true, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.norm_cast = Some(NormCastStep::Numerals);
        let r = self.simp_main(&mut ctx, e)?;
        let up = self.norm_cast_set("up");
        let mut ctx = SimpCtx::new(vec![up], cfg);
        ctx.simprocs = false;
        ctx.norm_cast = Some(NormCastStep::Up);
        let r2 = self.simp_main(&mut ctx, r.expr)?;
        let r = self.trans(r, r2)?;
        let squash = self.norm_cast_set("squash");
        let mut ctx = SimpCtx::new(vec![squash], cfg);
        ctx.simproc_only = Some("reduceCtorEq");
        let r3 = self.simp_main(&mut ctx, r.expr)?;
        self.trans(r, r3)
    }

    /// The `post` methods of `derive`'s first two passes.
    pub(super) fn norm_cast_post(&mut self, ctx: &mut SimpCtx, step: NormCastStep, e: Expr) -> R<Step> {
        match step {
            NormCastStep::Numerals => {
                let r = self.attempt(|me| me.numeral_to_coe(e));
                Ok(Step::Done(r.unwrap_or(SRes::same(e))))
            }
            // `upwardAndElim`.
            NormCastStep::Up => {
                let r = self.rewrite(ctx, e, true, false)?.unwrap_or(SRes::same(e));
                let s = self.splitting_procedure(r.expr)?;
                let r = self.trans(r, s)?;
                Ok(if r.expr == e { Step::Done(SRes::same(e)) } else { Step::Visit(r) })
            }
        }
    }

    /// `f` with the state restored when it fails (Lean's `try … catch`).
    fn attempt<A>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<A>>) -> Option<A> {
        let s = self.m.save();
        match f(self) {
            Ok(Some(a)) => Some(a),
            _ => {
                self.m.restore(s);
                None
            }
        }
    }

    /// `NormCast.prove`: a hypothesis whose type is `ty`.
    pub(super) fn local_of_type(&mut self, ty: Expr) -> R<Option<Expr>> {
        for x in self.local_hyps().into_iter().rev() {
            let xt = self.m.fdecl(x).ty;
            let s = self.m.save();
            if self.m.is_def_eq(ty, xt)? {
                return Ok(Some(self.m.st().fvar(x)));
            }
            self.m.restore(s);
        }
        Ok(None)
    }

    /// Lean's `isNumeral?`: the type and value of `Nat.zero` or `OfNat.ofNat α n _`.
    fn nc_numeral(&mut self, e: Expr) -> Option<(Expr, u64)> {
        if self.m.st_ref().is_const_of(e, self.m.k().nat_zero) {
            let nat = self.m.k().nat;
            return Some((self.m.st().cnst(nat, &[]), 0));
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if !self.m.st_ref().is_const_of(f, self.m.k().of_nat) || args.len() != 3 {
            return None;
        }
        let E::Nat(n) = self.m.st_ref().get(args[1]) else { return None };
        Some((args[0], n))
    }

    /// Lean's `isCoeOf?`: the coerced argument of an application of a coercion function.
    fn nc_coe_of(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let info = self.m.info().coes.get(&c)?;
        (args.len() == info.num_args as usize).then(|| args[info.coercee as usize])
    }

    /// `(e : ty)` by a coercion.
    fn nc_coe(&mut self, e: Expr, ty: Expr) -> R<Option<Expr>> {
        match self.coerce(e, ty) {
            Ok(r) => Ok(r),
            Err(crate::meta::Ex::Stuck) => Ok(None),
            Err(x) => Err(x),
        }
    }

    /// Lean's `mkAppOptM c args`: `c` applied to its parameters in order, `None` a new
    /// metavariable (synthesized when an instance).
    fn app_opt(&mut self, c: &str, args: &[Option<Expr>]) -> R<Option<Expr>> {
        let n = self.m.n(c);
        let Some(ci) = self.m.find(n) else { return Ok(None) };
        let k = ci.lparams.len();
        let us: Vec<Level> = self.fresh_levels(k);
        let mut f = self.m.st().cnst(n, &us);
        let mut t = self.m.infer(f)?;
        let mut insts = Vec::new();
        for &a in args {
            t = self.m.whnf(t);
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { return Ok(None) };
            let a = match a {
                Some(a) => {
                    let at = self.m.infer(a)?;
                    if !self.m.is_def_eq(d, at)? {
                        return Ok(None);
                    }
                    a
                }
                None => {
                    let mv = self.m.new_mvar(d, MKind::Natural);
                    if bi == BI::Inst {
                        insts.push(mv);
                    }
                    mv
                }
            };
            f = self.m.st().app(f, a);
            t = self.m.st().instantiate1(b, a);
        }
        for mv in insts {
            let mt = self.m.infer(mv)?;
            let mt = self.m.instantiate_mvars(mt);
            let Some(v) = self.m.synth_instance(mt)? else { return Ok(None) };
            if !self.m.is_def_eq(mv, v)? {
                return Ok(None);
            }
        }
        Ok(Some(self.m.instantiate_mvars(f)))
    }

    /// Lean's `mkNumeral α n`.
    fn nc_mk_numeral(&mut self, ty: Expr, n: u64) -> R<Option<Expr>> {
        let lit = self.m.st().nat_lit(n);
        self.app_opt("OfNat.ofNat", &[Some(ty), Some(lit), None])
    }

    /// Lean's `numeralToCoe`: `(n : α)` as `((n : ℕ) : α)` for `α` other than `ℕ`.
    fn numeral_to_coe(&mut self, e: Expr) -> R<Option<SRes>> {
        let Some((ty, n)) = self.nc_numeral(e) else { return Ok(None) };
        let w = self.m.whnf(ty);
        if self.m.st_ref().is_const_of(w, self.m.k().nat) {
            return Ok(None);
        }
        let lit = self.mk_nat_lit_expr(n);
        let Some(new) = self.app_opt("Nat.cast", &[Some(ty), None, Some(lit)])? else { return Ok(None) };
        self.prove_eq_using_down(e, new)
    }

    /// Lean's `proveEqUsingDown`: `a = b` by simplifying both with the `down` set at reducible
    /// transparency.
    fn prove_eq_using_down(&mut self, a: Expr, b: Expr) -> R<Option<SRes>> {
        let down = self.norm_cast_set("down");
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = (|| {
            let mut ctx = SimpCtx::new(vec![down], SimpCfg::default());
            let ra = self.simp_main(&mut ctx, a)?;
            let rb = self.simp_main(&mut ctx, b)?;
            if !self.m.is_def_eq(ra.expr, rb.expr)? {
                return Ok(None);
            }
            let rb_symm = match rb.proof {
                None => SRes::same(b),
                Some(p) => SRes { expr: b, proof: Some(self.mk_eq_symm(p)?) },
            };
            Ok(Some(self.trans(ra, rb_symm)?))
        })();
        self.m.set_transparency(old);
        r
    }

    /// Lean's `splittingProcedure`: `op (↑x : γ) (↑y : γ)` with `↑↑x = ↑x` provable by the `down`
    /// set becomes `op (↑↑x) (↑y)` (or symmetrically), and likewise with a numeral for `y` or `x`.
    fn splitting_procedure(&mut self, e: Expr) -> R<SRes> {
        let E::App(f, y) = self.m.st_ref().get(e) else { return Ok(SRes::same(e)) };
        let E::App(op, x) = self.m.st_ref().get(f) else { return Ok(SRes::same(e)) };
        let Ok(opt) = self.m.infer(op) else { return Ok(SRes::same(e)) };
        let E::Pi(_, _, g1, b1) = self.m.st_ref().get(opt) else { return Ok(SRes::same(e)) };
        let E::Pi(_, _, g2, ty) = self.m.st_ref().get(b1) else { return Ok(SRes::same(e)) };
        if self.m.st_ref().ex.lbr(g2) > 0 || self.m.st_ref().ex.lbr(ty) > 0 || !self.m.is_def_eq(g1, g2)? {
            return Ok(SRes::same(e));
        }
        let gamma = g1;
        // Both arguments coercions: a coercion added to one of them.
        let coes = (self.nc_coe_of(x), self.nc_coe_of(y));
        if let (Some(x1), Some(y1)) = coes {
            let r = self.attempt(|me| {
                let beta = me.m.infer(y1)?;
                let Some(c) = me.nc_coe(x1, beta)? else { return Ok(None) };
                let Some(x2) = me.nc_coe(c, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(x, x2)? else { return Ok(None) };
                let r = me.congr_app(SRes::same(op), h)?;
                Ok(Some(me.congr_fun_res(r, y)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
            let r = self.attempt(|me| {
                let alpha = me.m.infer(x1)?;
                let Some(c) = me.nc_coe(y1, alpha)? else { return Ok(None) };
                let Some(y2) = me.nc_coe(c, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(y, y2)? else { return Ok(None) };
                Ok(Some(me.congr_app(SRes::same(f), h)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        // A coercion and a numeral: the numeral as a coercion from the other type.
        if let (Some((_, n)), Some(x1)) = (self.nc_numeral(y), coes.0) {
            let r = self.attempt(|me| {
                let alpha = me.m.infer(x1)?;
                let Some(num) = me.nc_mk_numeral(alpha, n)? else { return Ok(None) };
                let Some(y2) = me.nc_coe(num, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(y, y2)? else { return Ok(None) };
                Ok(Some(me.congr_app(SRes::same(f), h)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        if let (Some((_, n)), Some(y1)) = (self.nc_numeral(x), coes.1) {
            let r = self.attempt(|me| {
                let beta = me.m.infer(y1)?;
                let Some(num) = me.nc_mk_numeral(beta, n)? else { return Ok(None) };
                let Some(x2) = me.nc_coe(num, gamma)? else { return Ok(None) };
                let Some(h) = me.prove_eq_using_down(x, x2)? else { return Ok(None) };
                let r = me.congr_app(SRes::same(op), h)?;
                Ok(Some(me.congr_fun_res(r, y)?))
            });
            if let Some(r) = r {
                return Ok(r);
            }
        }
        Ok(SRes::same(e))
    }

    /// Lean's `elabModCast` on `(e : _)` against `expected`, where it cannot postpone: `e`'s type
    /// and `expected` normalized by `derive` must agree, and `e` is cast along the two proofs.
    fn elab_mod_cast(&mut self, stx: &Syntax, expected: Expr) -> R<Expr> {
        let expected = self.m.instantiate_mvars(expected);
        let re = self.norm_cast_derive(expected)?;
        // Tactic blocks in `e` wait until its type has been unified with `expected`.
        let e = self.with_synthesize_partial(|el| el.elab_term(stx, None, true, true))?;
        let et = self.m.infer(e)?;
        let et = self.m.instantiate_mvars(et);
        let rt = self.norm_cast_derive(et)?;
        if !self.m.is_def_eq(rt.expr, re.expr)? {
            return err(format!("mod_cast: type mismatch: {} expected {}", self.show(rt.expr), self.show(re.expr)));
        }
        let re_symm = match re.proof {
            None => SRes::same(expected),
            Some(p) => SRes { expr: expected, proof: Some(self.mk_eq_symm(p)?) },
        };
        let r = self.trans(rt, re_symm)?;
        match r.proof {
            None => Ok(e),
            Some(p) => {
                let u = self.m.get_level(et)?;
                Ok(self.mk_const_app("cast", &[u], &[et, expected, p, e]))
            }
        }
    }

    /// Lean's `elabModCast`: `mod_cast e` against the expected type, both normalized by `derive`; `e` elaborated
    /// against the normalized type and cast along the two proofs. Postponed while either type has metavariables.
    pub(super) fn elab_mod_cast_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(expected) = expected else { return err("expected type must be known") };
        let expected = self.m.instantiate_mvars(expected);
        if self.m.st_ref().ex.has_mvar(expected) {
            self.try_postpone()?;
        }
        let re = self.norm_cast_derive(expected)?;
        let e = self.elab_term(&stx.arg(1), Some(re.expr), true, true)?;
        self.synthesize(Postpone::No)?;
        let et = self.m.infer(e)?;
        let et = self.m.instantiate_mvars(et);
        if self.m.st_ref().ex.has_mvar(et) {
            self.try_postpone()?;
        }
        let rt = self.norm_cast_derive(et)?;
        if !self.m.is_def_eq(rt.expr, re.expr)? {
            return err(format!("mod_cast: type mismatch: {} expected {}", self.show(rt.expr), self.show(re.expr)));
        }
        let re_symm = match re.proof {
            None => SRes::same(expected),
            Some(p) => SRes { expr: expected, proof: Some(self.mk_eq_symm(p)?) },
        };
        let r = self.trans(rt, re_symm)?;
        match r.proof {
            None => Ok(e),
            Some(p) => {
                let u = self.m.get_level(et)?;
                Ok(self.mk_const_app("cast", &[u], &[et, expected, p, e]))
            }
        }
    }

    /// `exact_mod_cast e`: `exact mod_cast (e : _)`.
    pub(super) fn tac_exact_mod_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let mark = self.m.num_mvars() as u32;
        let v = self.with_synthesize(|el| {
            let v = el.elab_mod_cast(&stx.arg(1), target)?;
            let vt = el.m.infer(v)?;
            if !el.m.is_def_eq(vt, target)? {
                return err("exact_mod_cast: type mismatch");
            }
            Ok(v)
        })?;
        let v = self.m.instantiate_mvars(v);
        if self.mvars_no_delayed_pub(v).iter().any(|&m| m >= mark) {
            return err("exact_mod_cast: the term has unassigned metavariables");
        }
        self.m.assign(g, v);
        goals.remove(0);
        Ok(())
    }

    /// `norm_cast (at loc)?`: `norm_cast0 (at loc)? <;> try trivial`, `norm_cast0` replacing the
    /// target and each hypothesis by what `derive` makes of it.
    pub(super) fn tac_norm_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (hyps, target) = match self.expand_location(&stx.arg(2)) {
            Some((hs, t)) => {
                let mut xs = Vec::new();
                for h in &hs {
                    let Some(n) = h.ident_name() else { return err("norm_cast at: hypothesis expected") };
                    let Some((x, _)) = self.resolve_local(n) else { return err("norm_cast at: unknown hypothesis") };
                    xs.push(self.m.fvar_id(x));
                }
                (xs, t)
            }
            // `at *`: the target, then the propositions no other declaration or the target depends on.
            None => (self.nondep_prop_hyps(g), true),
        };
        let mut inner = vec![g];
        if target {
            let g = self.main_goal(&mut inner)?;
            let t = self.enter_goal(g);
            let r = self.norm_cast_derive(t)?;
            self.nc_apply_target(g, t, r, &mut inner)?;
        }
        for x in hyps {
            let g = self.main_goal(&mut inner)?;
            self.enter_goal(g);
            let xt = self.m.fdecl(x).ty;
            let xt = self.m.instantiate_mvars(xt);
            let r = self.norm_cast_derive(xt)?;
            // `applySimpResultToLocalDecl` (not `replaceLocalDecl`): the other hypotheses keep their variables.
            if r.expr != xt {
                let p = self.get_proof(r)?;
                let u = self.m.get_level(xt)?;
                let xe = self.m.st().fvar(x);
                let hv = self.mk_const_app("Eq.mp", &[u], &[xt, r.expr, p, xe]);
                let ng = self.replace_hyp_simp_result(g, x, r.expr, hv)?;
                inner[0] = ng;
            }
        }
        let mut out = Vec::new();
        for h in inner {
            let mut one = vec![h];
            let _ = self.backtracking(&mut one, |me, gs| me.tac_trivial(gs));
            out.extend(one);
        }
        goals.splice(0..1, out);
        Ok(())
    }

    /// Lean's `getNondepPropHyps` of goal `g`: the propositions without a visible value that no later
    /// declaration's type or visible value and not the target mention. Implementation details take no
    /// part, and a `have`'s value is not visible (`LocalDecl.value?` without `allowNondep`).
    pub(super) fn nondep_prop_hyps(&mut self, g: u32) -> Vec<u32> {
        let target = self.goal_type(g);
        let locals = self.local_hyps();
        let mut candidates = rustc_hash::FxHashSet::default();
        let remove_deps = |el: &mut Self, expr, candidates: &mut rustc_hash::FxHashSet<u32>| {
            if candidates.is_empty() { return; }
            for id in el.fvars_of(expr) {
                candidates.remove(&el.m.st_ref().fvar_root(id));
            }
        };
        for &x in &locals {
            let d = self.m.fdecl(x);
            let (ty, value) = (d.ty, if d.nondep { None } else { d.val });
            remove_deps(self, ty, &mut candidates);
            if let Some(value) = value {
                remove_deps(self, value, &mut candidates);
            } else if self.m.is_prop(ty) {
                candidates.insert(self.m.st_ref().fvar_root(x));
            }
        }
        remove_deps(self, target, &mut candidates);
        locals.into_iter().filter(|&x| candidates.contains(&self.m.st_ref().fvar_root(x))).collect()
    }

    /// Lean's `applySimpResultToTarget`.
    fn nc_apply_target(&mut self, g: u32, t: Expr, r: SRes, goals: &mut Goals) -> R<()> {
        match r.proof {
            Some(p) => self.replace_target_eq(g, t, r.expr, p, Vec::new(), goals),
            None if r.expr == t => Ok(()),
            None => {
                let ng = self.new_goal_of(g, r.expr);
                self.m.assign(g, ng);
                goals[0] = self.mvar_id(ng);
                Ok(())
            }
        }
    }

    /// `push_cast [args] (at loc)?`: simp with the `push_cast` set instead of the default one,
    /// without failing when nothing changes.
    pub(super) fn tac_push_cast(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let only = stx.arg(3).nargs() > 0;
        let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), super::simp_args::SimpKind::Simp)?;
        if !only {
            let push = self.m.n("push_cast");
            ctx.sets = vec![push];
        }
        ctx.cfg.fail_if_unchanged = false;
        self.simp_location(&mut ctx, &stx.arg(5), goals)?;
        Ok(())
    }
}
