//! Lean's `abstractNestedProofs`: the proofs nested in a definition's value become auxiliary theorems `D._proof_i`.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `Meta.abstractNestedProofs` with auxiliary theorems named after `base` (`withDeclNameForAuxNaming`).
    pub(super) fn abstract_nested_proofs(&mut self, e: Expr, base: Name, cache: bool) -> R<Expr> {
        if self.m.is_proof(e)? {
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
    fn is_non_trivial_proof(&mut self, e: Expr) -> R<bool> {
        if !self.m.is_proof(e)? {
            return Ok(false);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let nested = self.m.n("Grind.nestedProof");
        if self.m.st_ref().const_name(f) == Some(nested) {
            return Ok(false);
        }
        let mut b = e;
        while let E::Lam(_, _, _, x) = self.m.st_ref().get(b) {
            b = x;
        }
        let (f, args2) = self.m.st_ref().app_args(b);
        let _ = args;
        Ok(!self.is_atomic_expr(f) || args2.iter().any(|&a| !self.is_atomic_expr(a)))
    }

    fn anp_visit(&mut self, e: Expr, base: Name, cache: bool, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if self.is_atomic_expr(e) {
            return Ok(e);
        }
        if let Some(&r) = memo.get(&e) {
            return Ok(r);
        }
        let r = if self.is_non_trivial_proof(e)? && !self.has_sorry(e) {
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
                                    xs.push(self.m.push_local(x, d, None, bi, false));
                                    b = body;
                                }
                                E::Let(x, t, v, body, nd) => {
                                    let t = self.m.st().instantiate_rev(t, &xs);
                                    let v = self.m.st().instantiate_rev(v, &xs);
                                    xs.push(self.m.push_local(x, t, Some(v), crate::expr::BI::Default, nd));
                                    b = body;
                                }
                                _ => break,
                            }
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        self.anp_visit_binders(&xs, base, cache, memo, |this, memo| {
                            let b = this.anp_visit(b, base, cache, memo)?;
                            this.mk_lambda_keeping_haves(&xs, b)
                        })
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
                            xs.push(self.m.push_local(x, d, None, bi, false));
                            b = body;
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        self.anp_visit_binders(&xs, base, cache, memo, |this, memo| {
                            let b = this.anp_visit(b, base, cache, memo)?;
                            this.m.mk_forall(&xs, b)
                        })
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

    /// Lean's `visitBinders`: every binder's type and value is visited in the telescope's own context, where
    /// all of `xs` still have their original declarations (a proof abstracted from a later binder's type closes
    /// over the earlier binders as they were), and `k` runs with the visited declarations.
    fn anp_visit_binders(
        &mut self,
        xs: &[Expr],
        base: Name,
        cache: bool,
        memo: &mut rustc_hash::FxHashMap<Expr, Expr>,
        k: impl FnOnce(&mut Self, &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr>,
    ) -> R<Expr> {
        let mut visited = Vec::with_capacity(xs.len());
        for &x in xs {
            let id = self.m.fvar_id(x);
            let (ty, val) = (self.m.fdecl(id).ty, self.m.fdecl(id).val);
            let ty = self.anp_visit(ty, base, cache, memo)?;
            let val = match val {
                Some(v) => Some(self.anp_visit(v, base, cache, memo)?),
                None => None,
            };
            visited.push((id, ty, val));
        }
        let orig: Vec<_> = visited.into_iter().map(|(id, ty, val)| (id, self.m.set_local_type_value(id, ty, val))).collect();
        let r = k(self, memo);
        for (id, (ty, val)) in orig {
            self.m.set_local_type_value(id, ty, val);
        }
        r
    }

    /// `mkLambdaFVars xs b (generalizeNondepLet := false)`: `let`s, `have`s included, stay `let`s.
    fn mk_lambda_keeping_haves(&mut self, xs: &[Expr], b: Expr) -> R<Expr> {
        use crate::meta::binding::{BindingOpts, Bound};
        let xs: Vec<Bound> = xs.iter().map(|&x| Bound::FVar(self.m.fvar_id(x))).collect();
        self.m.mk_binding_vars(&xs, b, BindingOpts {
            lambda: true, used_only: false, used_let_only: false,
            eta_reduce: false, generalize_nondep: false, mvar_bi: crate::expr::BI::Implicit,
        }, &[])
    }

    /// Whether `e` mentions `sorryAx`.
    pub(crate) fn has_sorry(&mut self, e: Expr) -> bool {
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
        beta_reduce_store(self.m.st(), e)
    }

    /// Lean's `mkAuxTheorem` with `zetaDelta`: the closure of `proof : ty` as an auxiliary lemma, applied to the
    /// variables it abstracts.
    pub(crate) fn mk_aux_theorem(&mut self, ty: Expr, proof: Expr, base: Name, cache: bool) -> R<Expr> {
        self.mk_aux_theorem_kind(ty, proof, true, "_proof", base, cache)
    }

    /// Lean's `mkAuxTheorem (zetaDelta) (kind?) (cache)`: the lemma `kind_i` of the closure of `proof : ty`, applied to
    /// the variables it abstracts.
    pub(crate) fn mk_aux_theorem_kind(&mut self, ty: Expr, proof: Expr, zeta_delta: bool, kind: &str, base: Name, cache: bool) -> R<Expr> {
        let c = self.mk_value_type_closure(ty, proof, zeta_delta)?;
        let name = self.with_aux_name_base(base, |me| me.mk_aux_lemma_kind(c.level_params.clone(), c.ty, c.value, kind, cache, false, false))?;
        let f = self.cnst(name, &c.level_args);
        Ok(self.m.st().apps(f, &c.expr_args))
    }

    /// Lean's `mkAuxLemma`: the auxiliary lemma `kind_i` of the declaration name generator, or with `cache` the
    /// module's lemma of the same key (statement, whether made outside the exporting context, `defeq`; a private
    /// context also reuses a public one) when it has the same universe parameters. A `_simp` lemma is exposed
    /// (`forceExpose`); `defeq` tags it `@[defeq]`, `infer_rfl` when `inferDefEqAttr` gives the tag.
    pub(crate) fn mk_aux_lemma_kind(&mut self, lparams: Vec<Name>, ty: Expr, value: Expr, kind: &str, cache: bool, infer_rfl: bool, defeq: bool) -> R<Name> {
        let private = !(self.module_file && self.exporting());
        if cache && let Some(n) = self.cached_aux_lemma(&lparams, ty, private, defeq) {
            return Ok(n);
        }
        let n = self.mk_aux_decl_name(kind);
        use super::super::decl::{AuxDecl, AuxKind};
        use crate::modules::Exported;
        let exporting = self.replace_exporting(false);
        let unsafe_ = self.mentions_unsafe(ty) || self.mentions_unsafe(value);
        self.set_exporting(exporting);
        let aux_kind = match (unsafe_, kind) {
            (true, _) => AuxKind::Def(crate::env::Hints::Opaque),
            (false, "_simp") => AuxKind::ExposedThm,
            (false, _) => AuxKind::Thm,
        };
        let exported = match (self.aux_export(n, aux_kind), kind) {
            (Exported::Axiom, "_simp") => Exported::AsIs,
            (exported, _) => exported,
        };
        self.add_aux_decl(AuxDecl { name: n, lparams, ty, value, kind: aux_kind, exported, unsafe_, partial: false, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(aux_kind, false);
        if defeq {
            self.tag_defeq(n);
        }
        if infer_rfl {
            self.infer_defeq_attr(n, ty, value)?;
        }
        self.module_aux_lemmas.push(super::super::AuxLemma { name: n, private, defeq });
        Ok(n)
    }

    /// The `auxLemmasExt` lookup: the latest lemma of the key, with the given universe parameters; for a private
    /// context, then the latest public one.
    pub(crate) fn cached_aux_lemma(&mut self, lparams: &[Name], ty: Expr, private: bool, defeq: bool) -> Option<Name> {
        let keys: &[bool] = if private { &[true, false] } else { &[false] };
        for &want in keys {
            let native = self.module_aux_lemmas.iter().rev().find_map(|l| {
                if l.private != want || l.defeq != defeq { return None; }
                let c = self.m.find(l.name)?;
                self.alpha_eq(c.ty, ty).then_some(l.name)
            });
            let n = native.or_else(|| self.interpreted_aux_lemma(ty, want, defeq));
            if let Some(n) = n && self.m.find(n).is_some_and(|c| c.lparams == lparams) {
                return Some(n);
            }
        }
        None
    }
}

fn beta_reduce_store(st: &mut crate::env::Store, e: Expr) -> Expr {
    st.replace(e, &mut |st, x, _| {
        if st.is_head_beta_target(x) {
            let r = st.head_beta(x);
            Some(beta_reduce_store(st, r))
        } else {
            None
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, expr::BI, meta::Meta};

    #[test]
    fn closure_abstracts_one_parameter_across_level_segments() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let name = e.m.n("u");
        let u = e.m.st.lv.param(name);
        let persistent = e.m.st.lv.persist(u).unwrap();
        assert_ne!(u, persistent);
        let succ = e.m.st.lv.succ(u);
        let ty = e.m.st.sort(succ);
        let value = e.m.st.sort(persistent);
        let closure = e.mk_value_type_closure(ty, value, true).unwrap();
        assert_eq!(closure.level_args, [u]);
        assert_eq!(e.m.infer(closure.value).unwrap(), closure.ty);
    }

    #[test]
    fn closure_reads_binder_dependencies_in_its_local_context() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let one = el.m.st.lv.of_nat(1);
        let sort = el.m.st.sort(one);
        let alpha = el.m.push_local_raw(Name::ANON, sort, None, BI::Default);
        let original = el.m.lctx();
        let id = el.m.fvar_id(alpha);
        el.m.set_lctx(crate::meta::Ctx(0));
        let current = el.m.push_local_alias(original, id, sort, None, false);
        let x = el.m.push_local_raw(Name::ANON, alpha, None, BI::Default);

        let closure = el.mk_value_type_closure(current, x, true).unwrap();
        assert_eq!(closure.expr_args, [current, x]);
        assert_eq!(el.m.infer(closure.value).unwrap(), closure.ty);
    }

    #[test]
    fn nested_proof_traversal_head_beta_reduces_lambda_binder_types() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let sort = e.m.st.sort(one);
        let body = e.m.st.bvar(0);
        let identity = e.m.st.lam(Name::ANON, BI::Default, sort, body);
        let domain = e.m.st.app(identity, prop);
        let name = e.m.n("p");
        let value = e.m.st.lam(name, BI::Default, domain, body);
        let expected = e.m.st.lam(name, BI::Default, prop, body);
        assert_eq!(e.abstract_nested_proofs(value, Name::ANON, false).unwrap(), expected);
    }
}
