//! Lean's `abstractNestedProofs`: the proofs nested in a definition's value become auxiliary theorems `D._proof_i`.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `Meta.abstractNestedProofs` with auxiliary theorems named after `base` (`withDeclNameForAuxNaming`).
    pub(super) fn abstract_nested_proofs(&mut self, e: Expr, base: Name, cache: bool) -> R<Expr> {
        if self.m.is_proof(e) {
            return Ok(e);
        }
        let mut memo = rustc_hash::FxHashMap::default();
        self.anp_visit(e, base, cache, &mut memo)
    }

    /// Whether `e` is a constant, sort, bound or free variable, literal or metavariable (Lean's `isAtomic`).
    fn is_atomic_expr(&self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::Const(..) | E::Sort(_) | E::BVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::MVar(_) | E::FVar(_))
    }

    /// Lean's `isNonTrivialProof`.
    fn is_non_trivial_proof(&mut self, e: Expr) -> bool {
        if !self.m.is_proof(e) {
            return false;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let nested = self.m.n("Grind.nestedProof");
        if self.m.st_ref().const_name(f) == Some(nested) {
            return false;
        }
        let mut b = e;
        while let E::Lam(_, _, _, x) = self.m.st_ref().get(b) {
            b = x;
        }
        let (f, args2) = self.m.st_ref().app_args(b);
        let _ = args;
        !self.is_atomic_expr(f) || args2.iter().any(|&a| !self.is_atomic_expr(a))
    }

    fn anp_visit(&mut self, e: Expr, base: Name, cache: bool, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if self.is_atomic_expr(e) {
            return Ok(e);
        }
        if let Some(&r) = memo.get(&e) {
            return Ok(r);
        }
        let r = if self.is_non_trivial_proof(e) && !self.has_sorry(e) {
            self.abstract_proof(e, base, cache, memo)?
        } else {
            match self.m.st_ref().get(e) {
                E::Lam(..) | E::Let(..) => {
                    let saved = self.m.lctx();
                    let r = (|| {
                        let mut xs = Vec::new();
                        let mut b = e;
                        loop {
                            match self.m.st_ref().get(b) {
                                E::Lam(x, bi, d, body) => {
                                    let d = self.m.st().instantiate_rev(d, &xs);
                                    let d = self.anp_visit(d, base, cache, memo)?;
                                    xs.push(self.m.push_local(x, d, None, bi, false));
                                    b = body;
                                }
                                E::Let(x, t, v, body, nd) => {
                                    let t = self.m.st().instantiate_rev(t, &xs);
                                    let v = self.m.st().instantiate_rev(v, &xs);
                                    let t = self.anp_visit(t, base, cache, memo)?;
                                    let v = self.anp_visit(v, base, cache, memo)?;
                                    xs.push(self.m.push_local(x, t, Some(v), crate::expr::BI::Default, nd));
                                    b = body;
                                }
                                _ => break,
                            }
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        let b = self.anp_visit(b, base, cache, memo)?;
                        self.mk_lambda_keeping_haves(&xs, b)
                    })();
                    self.m.set_lctx(saved);
                    r?
                }
                E::Pi(..) => {
                    let saved = self.m.lctx();
                    let r = (|| {
                        let mut xs = Vec::new();
                        let mut b = e;
                        while let E::Pi(x, bi, d, body) = self.m.st_ref().get(b) {
                            let d = self.m.st().instantiate_rev(d, &xs);
                            let d = self.anp_visit(d, base, cache, memo)?;
                            xs.push(self.m.push_local(x, d, None, bi, false));
                            b = body;
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        let b = self.anp_visit(b, base, cache, memo)?;
                        self.m.mk_forall(&xs, b)
                    })();
                    self.m.set_lctx(saved);
                    r?
                }
                E::MData(kv, b) => {
                    let b = self.anp_visit(b, base, cache, memo)?;
                    self.m.st().mdata(kv, b)
                }
                E::Proj(s, i, b) => {
                    let b = self.anp_visit(b, base, cache, memo)?;
                    self.m.st().mk(E::Proj(s, i, b))
                }
                E::App(..) => {
                    let (f, args) = self.m.st_ref().app_args(e);
                    let f = self.anp_visit(f, base, cache, memo)?;
                    let mut out = Vec::new();
                    for &a in args.iter() {
                        out.push(self.anp_visit(a, base, cache, memo)?);
                    }
                    self.m.st().apps(f, &out)
                }
                _ => e,
            }
        };
        memo.insert(e, r);
        Ok(r)
    }

    /// `mkLambdaFVars xs b (generalizeNondepLet := false)`: `let`s, `have`s included, stay `let`s.
    fn mk_lambda_keeping_haves(&mut self, xs: &[Expr], b: Expr) -> R<Expr> {
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let b = self.m.instantiate_mvars(b);
        let b = self.m.elim_mvar_deps(&ids, b)?;
        let mut r = self.m.st().abstract_fvars(b, &ids);
        for i in (0..xs.len()).rev() {
            let d = self.m.fdecl(ids[i]).clone();
            let t = self.m.st().abstract_fvars(d.ty, &ids[..i]);
            r = match d.val {
                Some(v) => {
                    let v = self.m.st().abstract_fvars(v, &ids[..i]);
                    self.m.st().mk(E::Let(d.name, t, v, r, d.nondep))
                }
                None => self.m.st().lam(d.name, d.bi, t, r),
            };
        }
        Ok(r)
    }

    /// Whether `e` mentions `sorryAx`.
    fn has_sorry(&mut self, e: Expr) -> bool {
        let sorry = self.m.n("sorryAx");
        self.mentions_any(e, &[sorry])
    }

    /// Lean's `abstractProof` with `postprocessType` the nested-proof visit.
    fn abstract_proof(&mut self, proof: Expr, base: Name, cache: bool, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        let ty = self.m.infer(proof)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.beta_reduce(ty);
        let ty = self.zeta_reduce(ty);
        let ty = self.anp_visit(ty, base, cache, memo)?;
        self.mk_aux_theorem(ty, proof, base, cache)
    }

    /// Lean's `Core.betaReduce`.
    pub(super) fn beta_reduce(&mut self, e: Expr) -> Expr {
        self.m.st().replace(e, &mut |st, x, _| {
            let (f, args) = st.app_args(x);
            if !args.is_empty() && matches!(st.get(f), E::Lam(..)) {
                let r = st.head_beta(x);
                Some(beta_reduce_store(st, r))
            } else {
                None
            }
        })
    }

    /// Lean's `mkAuxTheorem` with `zetaDelta`: the closure of `proof : ty` as an auxiliary lemma, applied to the
    /// variables it abstracts.
    pub(crate) fn mk_aux_theorem(&mut self, ty: Expr, proof: Expr, base: Name, cache: bool) -> R<Expr> {
        let c = self.mk_value_type_closure(ty, proof, true)?;
        let name = self.mk_aux_lemma(c.level_params.clone(), c.ty, c.value, base, cache);
        let f = self.cnst(name, &c.level_args);
        Ok(self.m.st().apps(f, &c.expr_args))
    }

    /// Lean's `mkAuxLemma`: a theorem `base._proof_i`, or with `cache` the module's latest auxiliary lemma of the
    /// same statement and universe parameters (keyed by privacy: a private context also reuses public ones).
    fn mk_aux_lemma(&mut self, lparams: Vec<Name>, ty: Expr, value: Expr, base: Name, cache: bool) -> Name {
        if cache {
            let ty0 = self.m.st().strip_mdata(ty);
            for n in self.module_aux_lemmas.clone().into_iter().rev() {
                if self.exporting && self.m.st_ref().names.is_private(n) {
                    continue;
                }
                let Some(k) = self.m.find(n) else { continue };
                let (lps, t) = (k.lparams.clone(), k.ty);
                if lps == lparams && self.alpha_eq(t, ty0) {
                    return n;
                }
            }
        }
        let n = self.with_aux_name_base(base, |me| me.mk_aux_decl_name("_proof"));
        self.add_aux_decl(super::super::decl::AuxDecl { name: n, lparams, ty, value, kind: super::super::decl::AuxKind::Thm }, None, None);
        self.module_aux_lemmas.push(n);
        n
    }
}

fn beta_reduce_store(st: &mut crate::env::Store, e: Expr) -> Expr {
    st.replace(e, &mut |st, x, _| {
        let (f, args) = st.app_args(x);
        if !args.is_empty() && matches!(st.get(f), E::Lam(..)) {
            let r = st.head_beta(x);
            Some(beta_reduce_store(st, r))
        } else {
            None
        }
    })
}
