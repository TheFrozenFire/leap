//! Lean's equation lemmas (`Meta/Eqns`, `Elab/PreDefinition/Eqns`): `f.eq_def : ∀ xs, f xs = body` and
//! `f.eq_1`, `f.eq_2`, …, realized on demand for definitions of earlier declarations with Lean's statements.
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{E, Expr};
use crate::meta::{R, Transparency, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `shouldGenerateEqnThms`: a definition, not a matcher, whose type is not a proposition.
    fn should_generate_eqn_thms(&mut self, c: Name) -> bool {
        let Some(k) = self.m.find(c) else { return false };
        let ty = k.ty;
        matches!(k.kind, Kind::Def { .. }) && !self.m.info().matchers.contains_key(&c) && !self.m.is_prop(ty)
    }

    /// Whether `c` is defined by recursion (Lean's `isRecursiveDefinition`).
    fn is_recursive_definition(&self, c: Name) -> bool {
        let i = self.m.info();
        i.structural_rec.contains_key(&c) || i.wf_rec.contains(&c) || i.partial_fixpoint.contains(&c)
    }

    /// Lean's `mkEqLikeNameFor`.
    fn eq_like_name(&mut self, c: Name, suffix: &str) -> Name {
        self.m.st().names.str(c, suffix)
    }

    /// Lean's `getUnfoldEqnFor?`: `c.eq_def`, realized when missing; for a non-recursive definition only when
    /// `non_rec`.
    pub fn unfold_eqn_for(&mut self, c: Name, non_rec: bool) -> R<Option<Name>> {
        let name = self.eq_like_name(c, "eq_def");
        if self.m.find(name).is_some() {
            return Ok(Some(name));
        }
        if !self.should_generate_eqn_thms(c) {
            return Ok(None);
        }
        if self.is_recursive_definition(c) {
            if self.m.info().structural_rec.contains_key(&c) {
                // Structural `mkUnfoldEq`: the equation of the pre-definition the equation info holds, which is
                // `c._sunfold`'s value.
                let su = self.m.st().names.str(c, "_sunfold");
                let Some(v) = self.m.find(su).and_then(|k| k.value()) else { return Ok(None) };
                let lparams = self.m.find(c).unwrap().lparams.clone();
                let v = self.m.st().strip_mdata(v);
                let (ty, rfl) = self.unfold_eq_type(c, &lparams, v, false)?;
                self.realize_eqn(name, lparams, ty, rfl);
                return Ok(Some(name));
            }
            // Well-founded recursion and fixpoints prove `c.eq_def` eagerly.
            return Ok(None);
        }
        if !non_rec {
            return Ok(None);
        }
        let k = self.m.find(c).cloned().unwrap();
        let v = k.value().unwrap();
        let (ty, rfl) = self.unfold_eq_type(c, &k.lparams, v, true)?;
        self.realize_eqn(name, k.lparams, ty, rfl);
        Ok(Some(name))
    }

    /// `∀ xs, c xs = body` for the value `fun xs => body` (with `letToHave` left out: realized statements keep
    /// `let`s), and whether `Eq.refl` proves it (Lean's `tryURefl`).
    fn unfold_eq_type(&mut self, c: Name, lparams: &[Name], value: Expr, cleanup: bool) -> R<(Expr, bool)> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = if cleanup { self.lambda_telescope_clean(value) } else { self.lambda_telescope(value) };
            let us: Vec<crate::level::Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let f = self.cnst(c, &us);
            let lhs = self.m.st().apps(f, &xs);
            let eq = self.mk_eq(lhs, body)?;
            let rfl = self.m.with_transparency(Transparency::Default, |m| m.is_def_eq(lhs, body)).unwrap_or(false);
            Ok((self.m.mk_forall(&xs, eq)?, rfl))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Add a realized equation lemma: visible for the rest of the declaration and not the gate's. It gets
    /// `@[defeq]` when Lean's `inferDefEqAttr` gives it: a `rfl` proof whose sides are definitionally equal at
    /// implicit transparency.
    fn realize_eqn(&mut self, name: Name, lparams: Vec<Name>, ty: Expr, rfl: bool) {
        if rfl {
            let saved = self.m.lctx();
            let (_, body) = self.m.forall_telescope(ty);
            let strict = match self.match_eq(body) {
                Some((_, l, r)) => self.m.with_transparency(Transparency::Implicit, |m| m.is_def_eq(l, r)).unwrap_or(false),
                None => false,
            };
            self.m.set_lctx(saved);
            if strict {
                self.m.info_mut().defeq.insert(name);
            }
        }
        self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
    }

    /// Lean's `getEqnsFor?`: `c.eq_1`, `c.eq_2`, …, the ones in the environment or realized.
    pub fn eqns_for(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        if !self.should_generate_eqn_thms(c) {
            return Ok(None);
        }
        // `alreadyGenerated?`.
        let eq1 = self.eq_like_name(c, "eq_1");
        if self.m.find(eq1).is_some() {
            let mut eqs = vec![eq1];
            loop {
                let n = self.eq_like_name(c, &format!("eq_{}", eqs.len() + 1));
                if self.m.find(n).is_none() {
                    break;
                }
                eqs.push(n);
            }
            return Ok(Some(eqs));
        }
        // `mkEqns`: the unfolding equation's statement split into one equation per case.
        let target = match self.unfold_eqn_for(c, false)? {
            Some(u) => self.m.find(u).unwrap().ty,
            None => {
                let k = self.m.find(c).cloned().unwrap();
                let v = k.value().unwrap();
                self.unfold_eq_type(c, &k.lparams, v, true)?.0
            }
        };
        let lparams = self.m.find(c).unwrap().lparams.clone();
        let saved = self.m.lctx();
        let types = (|| {
            let (xs, goal) = self.m.forall_telescope(target);
            self.mk_eqn_types(&xs, goal)
        })();
        self.m.set_lctx(saved);
        let types = types?;
        let mut names = Vec::new();
        for (i, ty) in types.into_iter().enumerate() {
            let n = self.eq_like_name(c, &format!("eq_{}", i + 1));
            let rfl = {
                let saved = self.m.lctx();
                let (_, body) = self.m.forall_telescope(ty);
                let r = match self.match_eq(body) {
                    Some((_, l, r)) => self.m.with_transparency(Transparency::Default, |m| m.is_def_eq(l, r)).unwrap_or(false),
                    None => false,
                };
                self.m.set_lctx(saved);
                r
            };
            self.realize_eqn(n, lparams.clone(), ty, rfl);
            names.push(n);
        }
        Ok(Some(names))
    }

    /// Lean's `mkEqnTypes` on the goal `goal` over the locals `xs`, for a right side with no `match` on a local to
    /// split: `expandRHS?`, then `saveEqn`.
    fn mk_eqn_types(&mut self, xs: &[Expr], goal: Expr) -> R<Vec<Expr>> {
        let Some((_, lhs, rhs)) = self.match_eq(goal) else { return err("mkEqnTypes: not an equation") };
        // `expand`: `let`s and metadata at the head of the right side.
        let mut rhs = rhs;
        loop {
            match self.m.st_ref().get(rhs) {
                E::Let(_, _, v, b, _) => rhs = self.m.st().instantiate1(b, v),
                E::MData(_, b) => rhs = b,
                _ => break,
            }
        }
        if self.has_match_on_local(rhs) {
            return err("equation lemmas that split a `match` are not supported yet");
        }
        let eq = self.mk_eq(lhs, rhs)?;
        // `saveEqn`: over the locals the equation mentions, in context order.
        let used: Vec<Expr> = xs.iter().copied().filter(|&x| self.has_local(eq, x) || xs.iter().any(|&y| y != x && self.has_local(eq, y) && self.depends_on_local(self.m.fdecl(self.m.fvar_id(y)).ty, x))).collect();
        Ok(vec![self.m.mk_forall(&used, eq)?])
    }

    /// Whether `e` has a matcher application with a local discriminant (Lean's `findMatchToSplit?`, without the
    /// `.brecOn`/`WellFounded.fix` cut-off).
    fn has_match_on_local(&mut self, e: Expr) -> bool {
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            if self.m.st_ref().ex.lbr(x) == 0
                && let Some(ma) = self.match_matcher_app(x, false)
                && ma.discrs.iter().any(|&d| matches!(self.m.st_ref().get(d), E::FVar(_)))
            {
                return true;
            }
            match self.m.st_ref().get(x) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }
}
