//! Mathlib's `rw!` (`Mathlib.Tactic.DepRewrite`), with its `castMode` configuration: like `rw`, but
//! subterms whose types depend on the rewritten term are cast (only proofs with `castMode := .proofs`,
//! the default, any term with `.all`), so the motive is type correct; the refl-casts are cleaned up
//! afterwards. Lean marks the casts it
//! inserts with metadata; here their motives' first binder carries the name `_depRewriteCast`.
use super::Elab;
use super::tactic::{Goals, Rule};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

/// `DepRewrite.Context` and the traversal's state.
struct DCtx {
    p: Expr,
    x: u32,
    h: u32,
    /// The value-less binders introduced, with the motives casting their types back.
    delta: Vec<(u32, Expr)>,
    /// The dependent `let` binders introduced.
    dlets: Vec<u32>,
    head: (Option<Head>, usize),
    cache: FxHashMap<Expr, Expr>,
    cast_mode: CastMode,
}

/// Mathlib's `CastMode`: which terms `rw!` may cast.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CastMode {
    Proofs,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Head {
    Const(Name),
    FVar(u32),
    MVar(u32),
    Proj(Name, u32),
    Sort,
    Lam,
    Pi,
    Lit(Expr),
}

impl<C: Core> Elab<C> {
    /// `rw! [rules] (at loc)?`: `rewrite!` with each rule, then the refl-casts cleaned up.
    pub(super) fn tac_dep_rw(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cast_mode = self.dep_rw_config(&stx.arg(1))?;
        let loc = stx.arg(3);
        self.with_rw_rules(&stx.arg(2), goals, |me, rule, symm, gs| {
            let Some((hyps, target)) = me.expand_location(&loc) else { return err("rw! at *: not supported") };
            for h in &hyps {
                let g = me.main_goal(gs)?;
                me.enter_goal(g);
                let Some(n) = h.ident_name() else { return err("rw! at: hypothesis expected") };
                let Some((x, _)) = me.resolve_local(n) else { return err("rw! at: unknown hypothesis") };
                let x = me.m.fvar_id(x);
                me.dep_rw_hyp(rule, symm, cast_mode, x, gs)?;
            }
            if target {
                me.dep_rw_target(rule, symm, cast_mode, gs)?;
            }
            Ok(())
        })
    }

    /// The configuration of `rw!`: `castMode` (`.proofs` by default), no other options.
    fn dep_rw_config(&mut self, cfg: &Syntax) -> R<CastMode> {
        let mut mode = CastMode::Proofs;
        for item in cfg.arg(0).args() {
            let it = item.arg(0);
            let key = it.arg(1).ident_name().map(|n| {
                let n = self.m.st().names.erase_macro_scopes(n);
                self.m.st_ref().names.display(n).to_string()
            });
            if it.kind() != self.m.n("Lean.Parser.Tactic.valConfigItem") || key.as_deref() != Some("castMode") {
                return err("rw!: unsupported configuration");
            }
            let v = it.arg(3);
            let val = (v.kind() == self.k.dot_ident).then(|| v.arg(1).ident_name()).flatten().map(|n| self.m.st_ref().names.display(n).to_string());
            mode = match val.as_deref() {
                Some("proofs") => CastMode::Proofs,
                Some("all") => CastMode::All,
                _ => return err("rw!: castMode .proofs or .all expected"),
            };
        }
        Ok(mode)
    }

    /// `depRwTarget`.
    fn dep_rw_target(&mut self, rule: Rule, symm: bool, cast_mode: CastMode, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let (e_new, prf, new) = self.with_synthesize(|el| el.dep_rewrite(target, rule, symm, cast_mode))?;
        self.replace_target_eq(g, target, e_new, prf, new, goals)?;
        let g = self.main_goal(goals)?;
        let t = self.goal_type(g);
        let t2 = self.cleanup_casts(t)?;
        if t2 != t {
            let ng = self.m.new_mvar(t2, MKind::SyntheticOpaque);
            self.m.assign(g, ng);
            goals[0] = self.mvar_id(ng);
        }
        Ok(())
    }

    /// `depRwLocalDecl`.
    fn dep_rw_hyp(&mut self, rule: Rule, symm: bool, cast_mode: CastMode, x: u32, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let xty = self.m.fdecl(x).ty;
        let xty = self.m.instantiate_mvars(xty);
        let (e_new, prf, new) = self.with_synthesize(|el| el.dep_rewrite(xty, rule, symm, cast_mode))?;
        let e_clean = self.cleanup_casts(e_new)?;
        // The hypothesis is replaced by `Eq.mp prf x`, at the cleaned-up (defeq) type.
        let prf = if e_clean == e_new {
            prf
        } else {
            let eq = self.mk_eq(xty, e_clean)?;
            self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, prf])
        };
        self.replace_hyp_eq(g, target, x, e_clean, prf, new, goals)
    }

    /// `MVarId.depRewrite` on `e`: the new term, the proof of `e = eNew` and the new goals.
    fn dep_rewrite(&mut self, e: Expr, rule: Rule, symm: bool, cast_mode: CastMode) -> R<(Expr, Expr, Goals)> {
        let mark = self.m.num_mvars() as u32;
        let heq_in = match rule {
            Rule::Stx(stx) => self.with_synthesize_partial(|el| el.elab_term(stx, None, true, true))?,
            Rule::Term(t) => t,
        };
        let ht = self.m.infer(heq_in)?;
        let ht = self.m.instantiate_mvars(ht);
        let n = self.expected_num_args(ht).0;
        let (ms, bis, ht) = self.meta_telescope(ht, n);
        let mut heq = self.m.st().apps(heq_in, &ms);
        let ht = self.m.instantiate_mvars(ht);
        let (hf, hargs) = self.m.st_ref().app_args(ht);
        let iff = self.m.st_ref().const_name(hf) == Some(self.m.n("Iff")) && hargs.len() == 2;
        let (alpha, mut lhs, mut rhs) = if iff {
            let (a, b) = (hargs[0], hargs[1]);
            heq = self.mk_const_app("propext", &[], &[a, b, heq]);
            (self.m.st().sort(crate::level::LevelStore::ZERO), a, b)
        } else {
            let Some(t) = self.match_eq(ht) else { return err("rw!: equality or iff proof expected") };
            t
        };
        if symm {
            heq = self.mk_eq_symm(heq)?;
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let lhs = self.m.instantiate_mvars(lhs);
        if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(lhs)), E::MVar(_)) {
            return err("rw!: pattern is a metavariable");
        }
        let e = self.m.instantiate_mvars(e);
        // `dabstract`.
        let saved = self.m.lctx();
        let tp = self.m.infer(lhs)?;
        let xn = self.m.n("x");
        let x = self.m.push_local(xn, tp, None, BI::Default, false);
        let eq = self.mk_eq(lhs, x)?;
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, eq, None, BI::Default, false);
        let (xi, hi) = (self.m.fvar_id(x), self.m.fvar_id(h));
        let head = self.dr_head(lhs);
        let mut cx = DCtx { p: lhs, x: xi, h: hi, delta: Vec::new(), dlets: Vec::new(), head, cache: FxHashMap::default(), cast_mode };
        let r = (|| {
            let body = self.dr_visit(&mut cx, e, None)?;
            if !self.m.st_ref().has_fvar(body) || !(self.mentions_fvar(body, xi) || self.mentions_fvar(body, hi)) {
                return err("rw!: did not find instance of the pattern in the target expression");
            }
            let e_abst = self.m.mk_lambda(&[x, h], body)?;
            let e_type = self.m.infer(e)?;
            let e_new0 = self.dr_replace(body, &[xi, hi], &[rhs, heq]);
            let nt = self.m.infer(e_new0)?;
            let s = self.m.save();
            self.m.enter_depth();
            let same = self.m.is_def_eq(nt, e_type);
            self.m.exit_depth();
            self.m.restore(s);
            let is_dep = !same?;
            let u1 = self.m.get_level(alpha)?;
            let u2 = self.m.get_level(e_type)?;
            let bt = self.m.infer(body)?;
            let motive = self.m.mk_lambda(&[x, h], bt)?;
            let (e_new, prf) = if is_dep {
                if cx.cast_mode == CastMode::Proofs && !self.m.is_prop(bt) {
                    return err("rw!: will not cast a term that is not a proof (castMode := .proofs)");
                }
                let Some(cb) = self.dr_cast_back(&mut cx, body, bt)? else { return err("rw!: internal error: the body should mention the pattern") };
                let e_new = self.dr_replace(cb, &[xi, hi], &[rhs, heq]);
                (e_new, self.mk_const_app("Mathlib.Tactic.DepRewrite.dcongrArg", &[u1, u2], &[alpha, lhs, rhs, motive, heq, e_abst]))
            } else {
                let hp = self.mk_const_app("Mathlib.Tactic.DepRewrite.hdcongrArg", &[u1, u2], &[alpha, lhs, rhs, motive, heq, e_abst]);
                (e_new0, self.mk_const_app("Mathlib.Tactic.DepRewrite.eq_of_heq", &[u2], &[e_type, e, e_new0, hp]))
            };
            Ok((e_new, prf))
        })();
        self.m.set_lctx(saved);
        let (e_new, prf) = r?;
        // `postprocessAppMVars`: instances synthesized, the other new metavariables goals.
        for (i, &m) in ms.iter().enumerate() {
            if bis[i] == BI::Inst && !self.m.is_assigned(self.mvar_id(m)) {
                let t = self.m.infer(m)?;
                let t = self.m.instantiate_mvars(t);
                if let Some(v) = self.m.synth_instance(t)? {
                    self.m.is_def_eq(m, v)?;
                }
            }
        }
        let mut new: Goals = ms.iter().map(|&m| self.mvar_id(m)).filter(|&m| !self.m.is_assigned(m)).collect();
        for m in self.mvars_no_delayed_pub(heq_in) {
            if m >= mark && !new.contains(&m) && !self.m.is_assigned(m) {
                new.push(m);
            }
        }
        Ok((self.m.instantiate_mvars(e_new), self.m.instantiate_mvars(prf), new))
    }

    fn mentions_fvar(&mut self, e: Expr, x: u32) -> bool {
        self.m.st_ref().has_fvar(e) && self.m.st().abstract_fvars(e, &[x]) != e
    }

    /// `replaceFVars`: the free variables `xs` replaced by `vs` simultaneously.
    fn dr_replace(&mut self, e: Expr, xs: &[u32], vs: &[Expr]) -> Expr {
        let a = self.m.st().abstract_fvars(e, xs);
        self.m.st().instantiate_rev(a, vs)
    }

    fn dr_head(&mut self, e: Expr) -> (Option<Head>, usize) {
        let (f, args) = self.m.st_ref().app_args(e);
        let h = match self.m.st_ref().get(f) {
            E::Const(c, _) => Some(Head::Const(c)),
            E::FVar(x) => Some(Head::FVar(x)),
            E::MVar(m) => Some(Head::MVar(m)),
            E::Proj(s, i, _) => Some(Head::Proj(s, i)),
            E::Sort(_) => Some(Head::Sort),
            E::Lam(..) => Some(Head::Lam),
            E::Pi(..) => Some(Head::Pi),
            E::Nat(_) | E::BigNat(_) | E::Str(_) => Some(Head::Lit(f)),
            _ => None,
        };
        (h, args.len())
    }

    /// Whether `te` mentions `x`, `h` or a binder of `Δ`/`δ`.
    fn dr_mentions(&mut self, cx: &DCtx, te: Expr) -> bool {
        if !self.m.st_ref().has_fvar(te) {
            return false;
        }
        let mut ids = vec![cx.x, cx.h];
        ids.extend(cx.delta.iter().map(|d| d.0));
        ids.extend(cx.dlets.iter().copied());
        self.m.st().abstract_fvars(te, &ids) != te
    }

    /// `zetaDelta e δ`: the values of the dependent `let` binders inlined.
    fn dr_zeta(&mut self, cx: &DCtx, e: Expr) -> Expr {
        let mut e = e;
        for &l in cx.dlets.iter().rev() {
            if let Some(v) = self.m.fdecl(l).val {
                e = self.dr_replace(e, &[l], &[v]);
            }
        }
        e
    }

    /// Lean's `mkEqRec motive e h`.
    fn dr_eq_rec(&mut self, motive: Expr, e: Expr, h: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let Some((alpha, a, b)) = self.match_eq(ht) else { return err("rw!: equality expected") };
        let et = self.m.infer(e)?;
        let u = self.m.get_level(et)?;
        let v = self.m.get_level(alpha)?;
        Ok(self.mk_const_app("Eq.rec", &[u, v], &[alpha, a, motive, e, b, h]))
    }

    /// `castBack?.motive`: `fun x' (h' : x = x') => te[x'/x, h.trans h'/h, …]`.
    fn dr_motive_back(&mut self, cx: &DCtx, te: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let xt = self.m.fdecl(cx.x).ty;
            let n1 = self.m.n("_depRewriteCast");
            let x2 = self.m.push_local(n1, xt, None, BI::Default, false);
            let xe = self.m.st().fvar(cx.x);
            let eq = self.mk_eq(xe, x2)?;
            let n2 = self.m.n("h'");
            let h2 = self.m.push_local(n2, eq, None, BI::Default, false);
            let te = self.dr_zeta(cx, te);
            let he = self.m.st().fvar(cx.h);
            let mut fs = vec![cx.x, cx.h];
            let mut es = vec![x2, self.mk_eq_trans(he, h2)?];
            for &(f, m) in &cx.delta {
                fs.push(f);
                let fe = self.m.st().fvar(f);
                es.push(self.dr_eq_rec(m, fe, h2)?);
            }
            let te = self.dr_replace(te, &fs, &es);
            self.m.mk_lambda(&[x2, h2], te)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `castBack?`: `e : te` cast to `te[p/x, rfl/h, …]` by `h.symm ▸ e`, when `te` mentions the
    /// generalization.
    fn dr_cast_back(&mut self, cx: &mut DCtx, e: Expr, te: Expr) -> R<Option<Expr>> {
        if !self.dr_mentions(cx, te) {
            return Ok(None);
        }
        let motive = self.dr_motive_back(cx, te)?;
        let he = self.m.st().fvar(cx.h);
        let hs = self.mk_eq_symm(he)?;
        Ok(Some(self.dr_eq_rec(motive, e, hs)?))
    }

    /// `castFwd`: `e : te[p/x, rfl/h, …]` cast to `te` by `h ▸ e`.
    fn dr_cast_fwd(&mut self, cx: &mut DCtx, e: Expr, te: Expr) -> R<Expr> {
        if !self.dr_mentions(cx, te) {
            return Ok(e);
        }
        let saved = self.m.lctx();
        let motive = (|| {
            let xt = self.m.fdecl(cx.x).ty;
            let n1 = self.m.n("_depRewriteCast");
            let x2 = self.m.push_local(n1, xt, None, BI::Default, false);
            let eq = self.mk_eq(cx.p, x2)?;
            let n2 = self.m.n("h'");
            let h2 = self.m.push_local(n2, eq, None, BI::Default, false);
            let te = self.dr_zeta(cx, te);
            let he = self.m.st().fvar(cx.h);
            let hs = self.mk_eq_symm(he)?;
            let tr = self.mk_eq_trans(hs, h2)?;
            let mut fs = vec![cx.x, cx.h];
            let mut es = vec![x2, h2];
            for &(f, m) in &cx.delta {
                fs.push(f);
                let fe = self.m.st().fvar(f);
                es.push(self.dr_eq_rec(m, fe, tr)?);
            }
            let te = self.dr_replace(te, &fs, &es);
            self.m.mk_lambda(&[x2, h2], te)
        })();
        self.m.set_lctx(saved);
        let motive = motive?;
        let he = self.m.st().fvar(cx.h);
        self.dr_eq_rec(motive, e, he)
    }

    fn dr_defeq_default(&mut self, a: Expr, b: Expr) -> R<bool> {
        let s = self.m.save();
        self.m.enter_depth();
        let t = if matches!(self.m.transparency(), T::All) { T::All } else { T::Default };
        let r = self.m.with_transparency(t, |m| m.is_def_eq(a, b));
        self.m.exit_depth();
        self.m.restore(s);
        r
    }

    /// `visitAndCast`: `visit`, then cast to `et` where the type differs.
    fn dr_visit_cast(&mut self, cx: &mut DCtx, e: Expr, et: Option<Expr>) -> R<Expr> {
        let e2 = self.dr_visit(cx, e, et)?;
        let Some(et) = et else { return Ok(e2) };
        let te2 = self.m.infer(e2)?;
        if self.dr_defeq_default(te2, et)? {
            return Ok(e2);
        }
        if cx.cast_mode == CastMode::Proofs && !self.m.is_prop(te2) {
            return err("rw!: will not cast a term that is not a proof (castMode := .proofs)");
        }
        match self.dr_cast_back(cx, e2, te2)? {
            Some(e3) => {
                let te3 = self.m.infer(e3)?;
                if self.dr_defeq_default(te3, et)? {
                    return Ok(e3);
                }
                self.dr_cast_fwd(cx, e3, et)
            }
            None => self.dr_cast_fwd(cx, e2, et),
        }
    }

    /// `visit`, cached by term.
    fn dr_visit(&mut self, cx: &mut DCtx, e: Expr, et: Option<Expr>) -> R<Expr> {
        if let Some(&r) = cx.cache.get(&e) {
            return Ok(r);
        }
        if !self.m.tick() {
            return err("rw!: out of fuel");
        }
        let r = self.dr_visit_inner(cx, e, et)?;
        cx.cache.insert(e, r);
        Ok(r)
    }

    /// `visitInner`.
    fn dr_visit_inner(&mut self, cx: &mut DCtx, e: Expr, et: Option<Expr>) -> R<Expr> {
        if self.dr_head(e) == cx.head && cx.head.0.is_some() {
            let s = self.m.save();
            if self.m.with_transparency(T::Reducible, |m| m.is_def_eq(e, cx.p))? {
                return Ok(self.m.st().fvar(cx.x));
            }
            self.m.restore(s);
        }
        match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let mut fup = self.dr_visit(cx, f, None)?;
                let tf = self.m.infer(fup)?;
                let tf = self.m.with_transparency(T::Default, |m| m.whnf(tf));
                let tr = match self.m.st_ref().get(tf) {
                    E::Pi(_, _, d, _) => d,
                    _ => {
                        let Some(f2) = self.dr_cast_back(cx, fup, tf)? else { return err("rw!: internal error: unexpected castBack failure") };
                        fup = f2;
                        let t2 = self.m.infer(f2)?;
                        let t2 = self.m.with_transparency(T::Default, |m| m.whnf(t2));
                        let E::Pi(_, _, d, _) = self.m.st_ref().get(t2) else { return err("rw!: internal error: function expected") };
                        d
                    }
                };
                let aup = self.dr_visit_cast(cx, a, Some(tr))?;
                Ok(self.m.st().app(fup, aup))
            }
            E::Proj(n, i, b) => {
                let bup = self.dr_visit(cx, b, None)?;
                let tb = self.m.infer(bup)?;
                let tw = self.m.with_transparency(T::Default, |m| m.whnf(tb));
                if self.m.st_ref().const_name(self.m.st_ref().app_fn(tw)) == Some(n) {
                    return Ok(self.m.st().mk(E::Proj(n, i, bup)));
                }
                let Some(b2) = self.dr_cast_back(cx, bup, tb)? else { return err("rw!: internal error: could not cast back") };
                Ok(self.m.st().mk(E::Proj(n, i, b2)))
            }
            E::Let(n, t, v, b, nondep) => {
                let tup = self.dr_visit(cx, t, None)?;
                let vup = self.dr_visit_cast(cx, v, Some(tup))?;
                let saved = self.m.lctx();
                let r = (|| {
                    let l = self.m.push_local(n, tup, Some(vup), BI::Default, nondep);
                    let li = self.m.fvar_id(l);
                    let body = self.m.st().instantiate1(b, l);
                    let bup = if nondep || !self.dr_mentions(cx, vup) {
                        let motive = self.dr_motive_back(cx, tup)?;
                        cx.delta.push((li, motive));
                        let r = self.dr_visit_cast(cx, body, et);
                        cx.delta.pop();
                        r?
                    } else {
                        cx.dlets.push(li);
                        let r = self.dr_visit_cast(cx, body, et);
                        cx.dlets.pop();
                        r?
                    };
                    let bab = self.m.st().abstract_fvars(bup, &[li]);
                    Ok(self.m.st().mk(E::Let(n, tup, vup, bab, nondep)))
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let tup = self.dr_visit(cx, t, None)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let l = self.m.push_local(n, tup, None, bi, false);
                    let li = self.m.fvar_id(l);
                    let motive = self.dr_motive_back(cx, tup)?;
                    cx.delta.push((li, motive));
                    let body = self.m.st().instantiate1(b, l);
                    let r = self.dr_visit(cx, body, None);
                    cx.delta.pop();
                    let bab = self.m.st().abstract_fvars(r?, &[li]);
                    Ok(if lam { self.m.st().lam(n, bi, tup, bab) } else { self.m.st().pi(n, bi, tup, bab) })
                })();
                self.m.set_lctx(saved);
                r
            }
            E::MData(kv, b) => {
                let b2 = self.dr_visit_cast(cx, b, et)?;
                Ok(self.m.st().mdata(kv, b2))
            }
            _ => Ok(e),
        }
    }

    /// `cleanupCasts` at default transparency: each inserted cast `Eq.rec … refl b h` with `a ≡ b`
    /// and the cast defeq to `refl` replaced by `refl`, top-down.
    fn cleanup_casts(&mut self, e: Expr) -> R<Expr> {
        let mut cache = FxHashMap::default();
        self.cleanup_go(e, &mut cache)
    }

    /// Whether `e` is a cast `rw!` inserted: `Eq.rec` with a motive marked `_depRewriteCast`.
    fn dr_is_cast(&mut self, e: Expr) -> bool {
        let (f, args) = self.m.st_ref().app_args(e);
        let mark = self.m.n("_depRewriteCast");
        args.len() == 6
            && self.m.st_ref().const_name(f) == Some(self.m.n("Eq.rec"))
            && matches!(self.m.st_ref().get(args[2]), E::Lam(x, ..) if x == mark)
    }

    fn cleanup_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let mut cur = e;
        if self.dr_is_cast(cur) {
            let (_, args) = self.m.st_ref().app_args(cur);
            if args.len() == 6 && self.dr_defeq_default(args[1], args[4])? && self.dr_defeq_default(cur, args[3])? {
                cur = args[3];
                let r = self.cleanup_go(cur, cache)?;
                cache.insert(e, r);
                return Ok(r);
            }
        }
        let r = match self.m.st_ref().get(cur) {
            E::App(f, a) => {
                let f2 = self.cleanup_go(f, cache)?;
                let a2 = self.cleanup_go(a, cache)?;
                if f2 == f && a2 == a { cur } else { self.m.st().app(f2, a2) }
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let lam = matches!(self.m.st_ref().get(cur), E::Lam(..));
                let t2 = self.cleanup_go(t, cache)?;
                let saved = self.m.lctx();
                let l = self.m.push_local(n, t2, None, bi, false);
                let li = self.m.fvar_id(l);
                let body = self.m.st().instantiate1(b, l);
                let b2 = self.cleanup_go(body, cache);
                self.m.set_lctx(saved);
                let bab = self.m.st().abstract_fvars(b2?, &[li]);
                if lam { self.m.st().lam(n, bi, t2, bab) } else { self.m.st().pi(n, bi, t2, bab) }
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.cleanup_go(t, cache)?;
                let v2 = self.cleanup_go(v, cache)?;
                let saved = self.m.lctx();
                let l = self.m.push_local(n, t2, Some(v2), BI::Default, nd);
                let li = self.m.fvar_id(l);
                let body = self.m.st().instantiate1(b, l);
                let b2 = self.cleanup_go(body, cache);
                self.m.set_lctx(saved);
                let bab = self.m.st().abstract_fvars(b2?, &[li]);
                self.m.st().mk(E::Let(n, t2, v2, bab, nd))
            }
            E::Proj(n, i, x) => {
                let x2 = self.cleanup_go(x, cache)?;
                if x2 == x { cur } else { self.m.st().mk(E::Proj(n, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.cleanup_go(x, cache)?;
                if x2 == x { cur } else { self.m.st().mdata(kv, x2) }
            }
            _ => cur,
        };
        cache.insert(e, r);
        Ok(r)
    }
}
