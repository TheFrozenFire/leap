//! Lean's equation lemmas (`Meta/Eqns`, `Elab/PreDefinition/Eqns`): `f.eq_def : ∀ xs, f xs = body` and
//! `f.eq_1`, `f.eq_2`, …, realized on demand for definitions of earlier declarations with Lean's statements.
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{E, Expr};
use crate::meta::{R, Transparency, err};
use crate::name::Name;

/// Reducibility when each definition enabled realizations. Imported declarations share the
/// import environment. Consecutive declarations with the same view share its persistent roots.
#[derive(Default)]
pub(in crate::elab) struct EquationViews {
    views: Vec<crate::info::Reducibility>,
    definitions: rustc_hash::FxHashMap<Name, usize>,
}

impl EquationViews {
    pub(in crate::elab) fn new_file(&mut self, red: &crate::info::Reducibility) {
        self.views.clear();
        self.definitions.clear();
        self.views.push(red.clone());
    }

    pub(in crate::elab) fn enable(&mut self, name: Name, red: &crate::info::Reducibility) {
        if self.definitions.contains_key(&name) { return; }
        if self.views.last().is_none_or(|v| !v.same_view(red)) {
            self.views.push(red.clone());
        }
        self.definitions.insert(name, self.views.len() - 1);
    }
}

impl<C: Core> Elab<C> {
    /// Equation proofs and attributes use the reducibility saved by `enableRealizationsForConst`.
    /// A different view needs its own unification and reduction caches.
    fn in_equation_view<T>(&mut self, owner: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        let view = self.equation_views.definitions.get(&owner).copied().or_else(|| {
            self.m.module_of(owner).filter(|&m| m != self.module).map(|_| 0)
        }).and_then(|i| self.equation_views.views.get(i));
        if let Some(red) = view.filter(|red| !red.same_view(&self.m.info().red)) {
            let env = self.m.realization_environment(false);
            let mut inner = self.m.fork_realization(&env);
            inner.info_mut().red = red.clone();
            let outer = std::mem::replace(&mut self.m, inner);
            let result = f(self);
            let inner = std::mem::replace(&mut self.m, outer);
            self.m.restore_realization(inner);
            result
        } else {
            f(self)
        }
    }

    fn infer_eqn_defeq_attr(&mut self, owner: Name, name: Name, ty: Expr, value: Expr) {
        if !self.is_rfl_proof(ty, value, true) { return; }
        if self.in_equation_view(owner, |me| me.strict_defeq(ty)).unwrap_or(false) {
            self.tag_defeq(name);
        }
        self.tag_backward_defeq(name);
    }

    /// Equation statement and proof construction run in their own realization branch. Nested reserved helpers use that
    /// branch, while the equation itself retains the caller's export context.
    fn eqn_realization_value<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::replace(&mut self.async_branch, true);
        let r = f(self);
        self.async_branch = saved;
        r
    }

    /// Lean's `shouldGenerateEqnThms`: a definition, not a matcher, whose type is not a proposition.
    fn should_generate_eqn_thms(&mut self, c: Name) -> bool {
        let Some(k) = self.m.find(c) else { return false };
        let ty = k.ty;
        matches!(k.kind, Kind::Def { .. }) && !self.m.info().matchers.contains_key(&c) && !self.m.is_prop(ty)
    }

    /// Whether `c` is defined by recursion (Lean's `isRecursiveDefinition`).
    pub(in crate::elab) fn is_recursive_definition(&self, c: Name) -> bool {
        let i = self.m.info();
        if i.structural_rec.contains_key(&c) || i.wf_rec.contains(&c) || i.partial_fixpoint.contains(&c) {
            return true;
        }
        // WF also marks its packed function as recursive. Its equation info belongs to the source
        // declaration, which is the prefix chosen by `mutualName` for a separate packed function.
        let owner = self.m.st_ref().names.prefix(c);
        match self.rec_eqn_infos.get(&owner) {
            Some(info) => matches!(&**info, super::fun_ind::RecEqnInfo::Wf { non_rec, .. } if *non_rec == c),
            None => self.m.env().wf.get(&owner).is_some_and(|info| info.non_rec == c),
        }
    }

    /// The functions of `c`'s recursive clique (Lean's `info.all` of a recursive definition), empty for a
    /// non-recursive one: `c` itself, which is what `mkEqnTypes`'s split rule reads.
    fn recursive_clique(&self, c: Name) -> Vec<Name> {
        if self.is_recursive_definition(c) { vec![c] } else { Vec::new() }
    }

    /// Lean's `mkEqLikeNameFor`: `c.suffix`, private to the current module unless `c`'s body is public.
    pub(in crate::elab) fn eq_like_name(&mut self, c: Name, suffix: &str) -> Name {
        let n = self.m.st().names.str(c, suffix);
        if self.has_exposed_body(c) { n } else { self.mk_private_name(n) }
    }

    /// Lean's `hasExposedBody`: outside the module system, any definition; in a module file, a definition whose
    /// body is public. Pending auxiliaries carry the export visibility assigned when they were added.
    pub(in super::super) fn has_exposed_body(&self, c: Name) -> bool {
        if !self.module_file {
            return true;
        }
        // After addDecl, attributes may run in a public scope even when importers
        // see the definition as an axiom. Use the export recorded on the constant.
        if c == self.decl_name && !(self.in_file && self.m.env().get(c).is_some()) {
            return self.exporting();
        }
        if let Some(d) = self.aux_decls.iter().rev().find(|d| d.name == c) {
            return d.exported == crate::modules::Exported::AsIs;
        }
        self.m.has_exposed_body(c)
    }

    /// Lean's `getUnfoldEqnFor?`: `c.eq_def`, realized when missing; for a non-recursive definition only when
    /// `non_rec`.
    pub fn unfold_eqn_for(&mut self, c: Name, non_rec: bool) -> R<Option<Name>> {
        let name = self.eq_like_name(c, "eq_def");
        let realizes = self.realizes(name);
        let r = self.in_empty_lctx(|me| me.with_exporting(false, |me| {
            me.without_tactic_hygiene(|me| me.unfold_eqn_for_core(c, non_rec))
        }))?;
        if realizes && r.is_some() {
            self.realized_on_branch(name);
        }
        Ok(r)
    }

    /// `getConstUnfoldEqnFor?`: the constant equality whose application at each
    /// argument is the pointwise unfolding equation.
    pub(in crate::elab) fn const_unfold_eqn_for(&mut self, c: Name) -> R<Option<Name>> {
        if self.unfold_eqn_for(c, true)?.is_none() { return Ok(None); }
        let name = self.eq_like_name(c, "eq_unfold");
        if self.realizes(name) {
            self.realize_const(name, |me| {
                let pointwise = me.unfold_eqn_for(c, true)?.expect("unfolding equation in its realization context");
                let info = me.m.find(pointwise).cloned().ok_or_else(|| crate::meta::Ex::error("missing unfolding equation"))?;
                let (ty, value) = me.in_empty_lctx(|me| me.with_new_mctx_depth(|me| {
                    let (xs, eq) = me.m.forall_telescope(info.ty);
                    let unexpected = || crate::meta::Ex::error(format!("Unexpected unfold theorem type {}", me.show(info.ty)));
                    let st = me.m.st_ref();
                    let (eq_head, eq_args) = st.app_args(eq);
                    if !st.is_const_of(eq_head, me.m.k().eq) || eq_args.len() != 3 {
                        return Err(unexpected());
                    }
                    let (f, args) = st.app_args(eq_args[1]);
                    let rhs = eq_args[2];
                    if st.const_name(f) != Some(c) || args.as_slice() != xs.as_slice() {
                        return Err(unexpected());
                    }
                    let rhs = me.m.mk_lambda(&xs, rhs)?;
                    let ty = me.mk_eq(f, rhs)?;
                    let value = if me.try_urefl(f, rhs) {
                        me.mk_eq_refl(f)?
                    } else {
                        let us = info.lparams.iter().map(|&n| me.m.st().lv.param(n)).collect::<Vec<_>>();
                        let theorem = me.m.st().cnst(pointwise, &us);
                        let mut proof = me.m.st().apps(theorem, &xs);
                        for &x in xs.iter().rev() {
                            let lam = me.m.mk_lambda(&[x], proof)?;
                            proof = me.mk_app_m("funext", &[lam])?;
                        }
                        proof
                    };
                    Ok((ty, value))
                }))?;
                me.add_realized_const(c, Const { name, lparams: info.lparams, ty, kind: Kind::Thm { value }, unsafe_: false })?;
                me.infer_eqn_defeq_attr(c, name, ty, value);
                Ok(())
            })?;
        }
        Ok(Some(name))
    }

    /// `f` in the empty local context (`withLCtx {} {}`), as the equation lemmas are made whatever goal asks for
    /// them.
    fn in_empty_lctx<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.m.lctx();
        self.m.set_lctx(crate::meta::Ctx::default());
        let r = f(self);
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `realizeConst` of `n` done: it is on the branch, and the caller's generator moves past a child
    /// (`wrapAsyncAsSnapshot`).
    pub(in crate::elab) fn realized_on_branch(&mut self, n: Name) {
        self.note_realized(n);
        self.aux_name_idx += 1;
    }

    fn unfold_eqn_for_core(&mut self, c: Name, non_rec: bool) -> R<Option<Name>> {
        let name = self.eq_like_name(c, "eq_def");
        if self.m.find(name).is_some() {
            return Ok(Some(name));
        }
        if !self.should_generate_eqn_thms(c) {
            return Ok(None);
        }
        if self.is_recursive_definition(c) {
            if self.m.info().structural_rec.contains_key(&c) {
                // Structural `mkUnfoldEq` uses the registered pre-definition, including unused lets.
                let Some(info) = self.m.env().structural.get(&c).cloned() else { return Ok(None) };
                let lparams = info.lparams;
                let v = self.m.st().strip_mdata(info.value);
                let (ty, rfl) = self.unfold_eq_type(c, &lparams, v, false)?;
                if self.in_file && !rfl {
                    // `Structural.mkProof`'s `go` tries `simpMatch?` before splitting on the argument: the equations
                    // of the matchers it visits are realized within this realization.
                    let matchers = self.simp_match_visits(v);
                    self.with_aux_name_base(name, |me| -> R<()> {
                        for m in matchers {
                            me.match_eqns(m)?;
                        }
                        Ok(())
                    })?;
                }
                if self.in_file && !rfl
                    && let Some(value) = self.eqn_realization_value(|me| me.structural_unfold_proof(c, ty))?
                {
                    self.add_realized_const(c, Const { name, lparams, ty, kind: Kind::Thm { value }, unsafe_: false })?;
                    return Ok(Some(name));
                }
                self.realize_unfold_eqn(c, name, lparams, ty, rfl)?;
                return Ok(Some(name));
            }
            // `copyPrivateUnfoldTheorem`: a definition by well-founded recursion of another module that does not
            // expose its body has its eagerly proved `eq_def` private to that module; this module's aliases it.
            if let Some(module) = self.m.module_of(c) {
                let user = self.private_to_user(c);
                let user_eq = self.m.st().names.str(user, "eq_def");
                let p = self.m.k().private_prefix;
                let p = self.m.st().names.append(p, module);
                let p = self.m.st().names.num(p, 0);
                let theirs = self.m.st().names.append(p, user_eq);
                if let Some(k) = self.m.find(theirs).cloned()
                    && matches!(k.kind, Kind::Thm { .. })
                {
                    let us: Vec<crate::level::Level> = k.lparams.iter().map(|&l| self.m.st().lv.param(l)).collect();
                    let value = self.m.st().cnst(theirs, &us);
                    self.add_realized_const(c, Const { name, lparams: k.lparams, ty: k.ty, kind: Kind::Thm { value }, unsafe_: false })?;
                    return Ok(Some(name));
                }
            }
            // `PartialFixpoint.getUnfoldFor?`; well-founded recursion proves `c.eq_def` eagerly.
            return Ok(self.pf_unfold_eq(c, name)?.then_some(name));
        }
        if !non_rec {
            return Ok(None);
        }
        let k = self.m.find(c).cloned().unwrap();
        let v = k.value().unwrap();
        let (ty, rfl) = self.unfold_eq_type(c, &k.lparams, v, true)?;
        self.realize_unfold_eqn(c, name, k.lparams, ty, rfl)?;
        Ok(Some(name))
    }

    /// A realized unfolding equation: in a file build one `Eq.refl` proves a constant of the module.
    fn realize_unfold_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr, rfl: bool) -> R<()> {
        if self.in_file && rfl {
            return self.add_rfl_eqn(for_const, name, lparams, ty);
        }
        self.realize_eqn(name, lparams, ty, rfl);
        Ok(())
    }

    /// `c.eq_def : ∀ xs, c xs = body` for the pre-definition `p` of a recursive function, realized as its statement.
    pub(super) fn realize_unfold_eq_statement(&mut self, p: &super::PreDef) -> R<()> {
        let name = self.eq_like_name(p.name, "eq_def");
        let (ty, rfl) = self.unfold_eq_type(p.name, &p.lparams, p.value, false)?;
        let ty = self.let_to_have(ty)?;
        self.realize_eqn(name, p.lparams.clone(), ty, rfl);
        Ok(())
    }

    /// The matchers whose equations `Split.simpMatch` asks for on `e` (`Simp.simpMatchCore`), in the order it visits
    /// them: each application of a matcher whose discriminants are not all constructor applications
    /// (`reduceRecMatcher?` reduces those), first visits only.
    fn simp_match_visits(&mut self, e: Expr) -> Vec<Name> {
        let mut out = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::App(..) => {
                    let (f, args) = self.m.st().app_args(e);
                    if let Some(c) = self.m.st_ref().const_name(f)
                        && let Some(mi) = self.m.info().matchers.get(&c).cloned()
                    {
                        let first = mi.num_params as usize + 1;
                        let discrs = args.get(first..first + mi.num_discrs as usize).unwrap_or_default().to_vec();
                        let reducible = !discrs.is_empty() && discrs.iter().all(|&d| {
                            let w = self.m.whnf(d);
                            let h = self.m.st_ref().app_fn(w);
                            self.m.st_ref().const_name(h).is_some_and(|n| matches!(self.m.const_kind(n), Some(Kind::Ctor { .. })))
                        });
                        if !reducible && !out.contains(&c) {
                            out.push(c);
                        }
                    }
                    for &a in args.iter().rev() {
                        stack.push(a);
                    }
                    stack.push(f);
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    stack.push(b);
                    stack.push(t);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(b);
                    stack.push(v);
                    stack.push(t);
                }
                E::MData(_, x) | E::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        out
    }

    /// Lean's `tryURefl`: `Eq.refl` proves `l = r`, with smart unfolding off.
    fn try_urefl(&mut self, l: Expr, r: Expr) -> bool {
        self.m.with_smart_unfolding(false, |m| m.with_transparency(Transparency::Default, |m| m.is_def_eq(l, r))).unwrap_or(false)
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
            let rfl = self.try_urefl(lhs, body);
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
            self.m.info_mut().backward_defeq.insert(name);
        }
        self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
    }

    /// Lean's `mkEqns`'s `doRealize` in a file build for an equation `tryURefl` proves: the theorem
    /// `fun xs => @Eq.refl α lhs` over the equation's binders (`intros`), its unused hypotheses removed
    /// (`removeUnusedEqnHypotheses`), a constant of the module, tagged `@[defeq]` by `inferDefEqAttr`.
    fn add_rfl_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr) -> R<()> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.m.forall_telescope(ty);
            let (f, args) = self.m.st_ref().app_args(body);
            let E::Const(_, us) = self.m.st_ref().get(f) else { return err("equation lemma statement is not an equation") };
            let (alpha, lhs) = (args[0], args[1]);
            let eq_refl = self.m.n("Eq.refl");
            let eq_refl = self.m.st().cnst_l(eq_refl, us);
            let proof = self.m.st().apps(eq_refl, &[alpha, lhs]);
            self.m.mk_lambda(&xs, proof)
        })();
        self.m.set_lctx(saved);
        let (ty, value) = self.finish_eqn_proof(ty, r?)?;
        self.add_realized_const(for_const, Const { name, lparams, ty, kind: Kind::Thm { value }, unsafe_: false })?;
        self.infer_eqn_defeq_attr(for_const, name, ty, value);
        Ok(())
    }

    /// `mkEqnProof` introduces accessible binder names. `removeUnusedEqnHypotheses` keeps the original
    /// statement when all binders are used; otherwise it rebuilds it from the proof's local context.
    fn finish_eqn_proof(&mut self, ty: Expr, value: Expr) -> R<(Expr, Expr)> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut names = Vec::new();
            let mut xs = Vec::new();
            let mut body = ty;
            let mut proof = value;
            while let E::Lam(n, bi, d, b) = self.m.st_ref().get(proof) {
                let E::Pi(_, _, _, tb) = self.m.st_ref().get(body) else { return err("equation proof has too many binders") };
                let n = self.unused_name(n, &names);
                names.push(n);
                let x = self.m.push_local(n, d, None, bi, false);
                xs.push(x);
                body = self.m.st().instantiate1(tb, x);
                proof = self.m.st().instantiate1(b, x);
            }
            let mut used = self.fvars_of(body);
            used.extend(self.fvars_of(proof));
            let mut kept = Vec::new();
            for &x in xs.iter().rev() {
                let id = self.m.fvar_id(x);
                if used.contains(&id) {
                    used.extend(self.fvars_of(self.m.fdecl(id).ty));
                    kept.push(x);
                }
            }
            kept.reverse();
            let ty = if kept.len() == xs.len() { ty } else { self.m.mk_forall(&kept, body)? };
            Ok((ty, self.m.mk_lambda(&kept, proof)?))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkEqns` up to the statements: the unfolding equation split into one equation per case.
    pub fn eqn_statements(&mut self, c: Name) -> R<Vec<Expr>> {
        self.without_tactic_hygiene(|me| me.eqn_statements_core(c))
    }

    fn eqn_statements_core(&mut self, c: Name) -> R<Vec<Expr>> {
        let target = match self.unfold_eqn_for(c, false)? {
            Some(u) => self.m.find(u).unwrap().ty,
            None => {
                let k = self.m.find(c).cloned().unwrap();
                let v = k.value().unwrap();
                // `unfoldThmType` constructs only the statement; `tryURefl` belongs to proof construction.
                let saved = self.m.lctx();
                let r = (|| {
                    let (xs, body) = self.lambda_telescope_clean(v);
                    let us: Vec<crate::level::Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                    let f = self.cnst(c, &us);
                    let lhs = self.m.st().apps(f, &xs);
                    let eq = self.mk_eq(lhs, body)?;
                    self.m.mk_forall(&xs, eq)
                })();
                self.m.set_lctx(saved);
                r?
            }
        };
        let saved = self.m.lctx();
        let types = (|| {
            let (xs, goal) = self.m.forall_telescope(target);
            let names = self.recursive_clique(c);
            self.mk_eqn_types(&names, &xs, goal)
        })();
        self.m.set_lctx(saved);
        types
    }

    /// Lean's `getEqnsFor?`: `c.eq_1`, `c.eq_2`, …, the ones in the environment or realized.
    pub fn eqns_for(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        // One `realizeConst` for each equation; `alreadyGenerated?` sees the branch only, so lemmas an earlier
        // declaration's asynchronous proof made are realized again.
        let eq1 = self.eq_like_name(c, "eq_1");
        let realizes = self.realizes(eq1);
        let r = self.in_empty_lctx(|me| me.without_tactic_hygiene(|me| me.eqns_for_core(c)))?;
        if let Some(eqs) = &r {
            if realizes {
                for &n in eqs {
                    self.realized_on_branch(n);
                }
            }
            self.register_eqn_thms(c, eqs);
        }
        Ok(r)
    }

    fn eqns_for_core(&mut self, c: Name) -> R<Option<Vec<Name>>> {
        // getEqnsFor? checks findAsync? in the caller's environment. An unexposed
        // definition is an axiom there when exporting, even with an `import all`.
        // getUnfoldEqnFor?, by contrast, checks the private environment.
        if self.exporting() && !self.has_exposed_body(c) || !self.should_generate_eqn_thms(c) {
            return Ok(None);
        }
        // `alreadyGenerated?`. Equations an earlier declaration's asynchronous proof realized are not on this branch:
        // `mkEqns` runs again, realizing the unfolding lemma and the matchers' equations here.
        let eq1 = self.eq_like_name(c, "eq_1");
        if self.m.find(eq1).is_some() {
            if self.realizes(eq1) {
                self.eqn_realization_value(|me| me.eqn_statements(c))?;
            }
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
        // The registered `GetEqnsFn`s: the equations an `@[eqns]` attribute gave `c` (Mathlib's `eqnsAttribute`).
        if let Some(thms) = self.m.info().eqns.get(&c) {
            return Ok(Some(thms.clone()));
        }
        let lparams = self.m.find(c).unwrap().lparams.clone();
        let types = self.eqn_realization_value(|me| me.eqn_statements(c))?;
        let mut names = Vec::new();
        for (i, ty) in types.into_iter().enumerate() {
            let n = self.eq_like_name(c, &format!("eq_{}", i + 1));
            let rfl = self.in_equation_view(c, |me| {
                let saved = me.m.lctx();
                let (_, body) = me.m.forall_telescope(ty);
                let r = me.match_eq(body).is_some_and(|(_, l, r)| me.try_urefl(l, r));
                me.m.set_lctx(saved);
                r
            });
            if self.in_file && rfl {
                self.add_rfl_eqn(c, n, lparams.clone(), ty)?;
            } else if self.in_file
                && let Some(value) = self.eqn_realization_value(|me| me.prove_eqn_from_unfold(c, ty))?
            {
                let (ty, value) = self.finish_eqn_proof(ty, value)?;
                self.add_realized_const(c, Const { name: n, lparams: lparams.clone(), ty, kind: Kind::Thm { value }, unsafe_: false })?;
                // `mkEqns`' `doRealize`: `inferDefEqAttr`.
                self.infer_eqn_defeq_attr(c, n, ty, value);
            } else if self.in_file
                && let Some(value) = self.eqn_realization_value(|me| me.prove_by_cases(ty, 0))?
            {
                let (ty, value) = self.finish_eqn_proof(ty, value)?;
                self.add_realized_const(c, Const { name: n, lparams: lparams.clone(), ty, kind: Kind::Thm { value }, unsafe_: false })?;
                // `mkEqns`' `doRealize`: `inferDefEqAttr`.
                self.infer_eqn_defeq_attr(c, n, ty, value);
            } else if self.in_file
                && let Some(value) = self.eqn_realization_value(|me| me.mk_eqn_proof_goal(c, ty))?
            {
                let (ty, value) = self.finish_eqn_proof(ty, value)?;
                self.add_realized_const(c, Const { name: n, lparams: lparams.clone(), ty, kind: Kind::Thm { value }, unsafe_: false })?;
                // `mkEqns`' `doRealize`: `inferDefEqAttr`.
                self.infer_eqn_defeq_attr(c, n, ty, value);
            } else {
                self.realize_eqn(n, lparams.clone(), ty, rfl);
            }
            names.push(n);
        }
        Ok(Some(names))
    }

    /// Lean's `mkEqnProof`: introduce the binders and try reflexivity, then unfold the
    /// left side with its unfolding theorem or by delta reduction and prove the new goal.
    fn mk_eqn_proof_goal(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let base = self.m.lctx();
        let mv = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
        let saved = self.m.save();
        let r = (|| -> R<bool> {
            let mut n = 0;
            let mut t = ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                n += 1;
                t = b;
            }
            let g = self.mvar_id(mv);
            let (_, g) = self.intro_n(g, n, &[], false, true)?;
            if self.eqn_goal_refl(g)? {
                return Ok(true);
            }
            let target = self.goal_type(g);
            let Some((_, lhs, rhs)) = self.match_eq(target) else { return Ok(false) };
            let (f, args) = self.m.st_ref().app_args(lhs);
            let E::Const(fc, us) = self.m.st_ref().get(f) else { return Ok(false) };
            if fc != c {
                return Ok(false);
            }
            let args = args.to_vec();
            let g = if let Some(unfold) = self.unfold_eqn_for(c, false)? {
                let thm = self.m.st().cnst_l(unfold, us);
                let h = self.m.st().apps(thm, &args);
                let ty = self.m.infer(h)?;
                let Some((_, _, lhs2)) = self.match_eq(ty) else { return Ok(false) };
                let target = self.mk_eq(lhs2, rhs)?;
                let next = self.new_goal_of(g, target);
                let proof = self.mk_eq_trans(h, next)?;
                self.m.assign(g, proof);
                self.mvar_id(next)
            } else {
                let Some(v) = self.m.instantiate_value(c, us) else { return Ok(false) };
                let lhs2 = self.m.st().beta(v, &args);
                self.replace_eq_lhs(g, lhs2, rhs)?
            };
            self.eqn_proof_go(g, 0)
        })();
        self.m.set_lctx(base);
        match r {
            Ok(true) => Ok(Some(self.m.instantiate_mvars(mv))),
            _ => {
                self.m.restore(saved);
                Ok(None)
            }
        }
    }

    /// The goal `g : lhs = rhs` replaced by `lhs2 = rhs`, `lhs2` definitionally equal to `lhs`.
    fn replace_eq_lhs(&mut self, g: u32, lhs2: Expr, rhs: Expr) -> R<u32> {
        let target = self.goal_type(g);
        let t = self.mk_eq(lhs2, rhs)?;
        let t = self.m.instantiate_mvars(t);
        if target == t {
            return Ok(g);
        }
        let ng = self.new_goal_of(g, t);
        // `replaceTargetDefEq` keeps an expected-type checkpoint. Equation attribute inference observes it:
        // unfolding an irreducible definition must not turn its equation into a `backward_defeq` lemma.
        let u = self.m.get_level(target)?;
        let proof = self.mk_const_app("id", &[u], &[target, ng]);
        self.m.assign(g, proof);
        Ok(self.mvar_id(ng))
    }

    /// `tryURefl`: the goal's sides definitionally equal, closed by `Eq.refl`.
    fn eqn_goal_refl(&mut self, g: u32) -> R<bool> {
        let target = self.goal_type(g);
        let Some((alpha, l, r)) = self.match_eq(target) else { return Ok(false) };
        if !self.try_urefl(l, r) {
            return Ok(false);
        }
        let u = self.m.get_level(alpha)?;
        let p = self.mk_const_app("Eq.refl", &[u], &[alpha, l]);
        self.m.assign(g, p);
        Ok(true)
    }

    /// `mkEqnProof.go`: `rfl`, `contradiction`, `whnfReducibleLHS?`, `simp` with the hypotheses (`simpTargetStar`),
    /// then `casesOnStuckLHS?` or `splitTarget?`, each new goal again.
    pub(in crate::elab) fn eqn_proof_go(&mut self, g: u32, depth: usize) -> R<bool> {
        if depth > 32 {
            return Ok(false);
        }
        if self.eqn_goal_refl(g)? {
            return Ok(true);
        }
        let s = self.m.save();
        if self.contradiction_core(g)? {
            return Ok(true);
        }
        self.m.restore(s);
        let target = self.goal_type(g);
        let Some((_, lhs, rhs)) = self.match_eq(target) else { return Ok(false) };
        // `whnfReducibleLHS?`.
        let lhs_r = self.m.whnf_r(lhs);
        if lhs_r != lhs {
            let g2 = self.replace_eq_lhs(g, lhs_r, rhs)?;
            return self.eqn_proof_go(g2, depth + 1);
        }
        // `simpTargetStar` with `dsimp := false` and no simprocs.
        {
            let cfg = crate::elab::simp::SimpCfg { dsimp: false, fail_if_unchanged: false, ..Default::default() };
            let mut ctx = crate::elab::simp::SimpCtx::new(Vec::new(), cfg);
            ctx.simprocs = false;
            self.goal_type(g);
            for x in self.m.ctx_fvars(self.m.lctx()) {
                let t = self.m.fdecl(x).ty;
                if self.m.is_prop(t) {
                    let xe = self.m.st().fvar(x);
                    self.add_hyp_thm_pub(&mut ctx, xe)?;
                }
            }
            let s = self.m.save();
            match self.simp_target(&mut ctx, g) {
                Ok(None) => return Ok(true),
                Ok(Some(g2)) if g2 != g => return self.eqn_proof_go(g2, depth + 1),
                _ => self.m.restore(s),
            }
        }
        // `casesOnStuckLHS?`.
        let w = self.m.whnf(lhs);
        let (rf, rargs) = self.m.st_ref().app_args(w);
        if let Some(Kind::Rec { nparams, nindices, nmotives, nminors, .. }) = self.m.st_ref().const_name(rf).and_then(|r| self.m.find(r).map(|k| k.kind.clone()))
            && let Some(&major) = rargs.get((nparams + nmotives + nminors + nindices) as usize)
            && let E::FVar(x) = self.m.st_ref().get(major)
        {
            let s = self.m.save();
            if let Ok(sgs) = self.meta_cases(g, x, &[], false, None) {
                let mut ok = true;
                for sg in sgs {
                    if !self.eqn_proof_go(sg.g, depth + 1)? {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Ok(true);
                }
            }
            self.m.restore(s);
        }
        // `splitTarget?`.
        let Some(gs) = self.split_target(g)? else { return Ok(false) };
        for sg in gs {
            if !self.eqn_proof_go(sg, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `mkEqnProof`'s `unfoldLHS`: specialize the unfolding theorem, then prove the resulting equation
    /// by cases and compose the two equalities. Well-founded definitions need this instead of delta reduction.
    fn prove_eqn_from_unfold(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let Some(unfold) = self.unfold_eqn_for(c, false)? else { return Ok(None) };
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.m.forall_telescope(ty);
            let Some((alpha, lhs, rhs)) = self.match_eq(body) else { return Ok(None) };
            let (f, args) = self.m.st_ref().app_args(lhs);
            let E::Const(n, us) = self.m.st_ref().get(f) else { return Ok(None) };
            if n != c {
                return Ok(None);
            }
            let args = args.to_vec();
            let h = self.m.st().cnst_l(unfold, us);
            let h = self.m.st().apps(h, &args);
            let ht = self.m.infer(h)?;
            let Some((_, unfolded_lhs, unfolded)) = self.match_eq(ht) else { return Ok(None) };
            if !self.m.is_def_eq(lhs, unfolded_lhs)? {
                return Ok(None);
            }
            // Proved over the equation's variables, which the cases split and whose hypotheses refute overlaps.
            let target = self.mk_eq(unfolded, rhs)?;
            let target = self.m.mk_forall(&xs, target)?;
            let Some(h2) = self.prove_by_cases(target, 0)? else { return Ok(None) };
            let h2 = self.m.st().beta(h2, &xs);
            let u = self.m.get_level(alpha)?;
            let proof = self.mk_const_app("Eq.trans", &[u], &[alpha, lhs, unfolded, rhs, h, h2]);
            Ok(Some(self.m.mk_lambda(&xs, proof)?))
        })();
        self.m.set_lctx(saved);
        r
    }

}

#[cfg(test)]
mod equation_finalizer_tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;
    use crate::meta::Meta;

    fn statement(unused: bool) -> (Elab<Meta>, Expr, Expr) {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let base = e.m.n("x");
        let pn = e.inaccessible(base);
        let hn = e.inaccessible(base);
        let prop = e.m.st.prop();
        let p = e.m.push_local(pn, prop, None, BI::Default, false);
        let h = e.m.push_local(hn, p, None, BI::Default, false);
        let mut xs = vec![p, h];
        if unused {
            let name = e.m.n("unused");
            xs.push(e.m.push_local(name, p, None, BI::Default, false));
        }
        let ty = e.m.mk_forall(&xs, p).unwrap();
        let value = e.m.mk_lambda(&xs, h).unwrap();
        (e, ty, value)
    }

    #[test]
    fn equation_finalizer_preserves_statement_names_without_unused_hypotheses() {
        let (mut e, ty, value) = statement(false);
        let (result, value) = e.finish_eqn_proof(ty, value).unwrap();
        assert_eq!(result, ty);
        assert!(e.m.is_type_correct(value));
    }

    #[test]
    fn equation_finalizer_rebuilds_pruned_statement_with_accessible_names() {
        let (mut e, ty, value) = statement(true);
        let (result, value) = e.finish_eqn_proof(ty, value).unwrap();
        let E::Pi(pn, _, _, body) = e.m.st.get(result) else { panic!("proposition binder") };
        let E::Pi(hn, _, _, body) = e.m.st.get(body) else { panic!("proof binder") };
        assert_eq!(e.m.st.names.display(pn), "x");
        assert_eq!(e.m.st.names.display(hn), "x_1");
        assert!(matches!(e.m.st.get(body), E::BVar(1)));
        assert!(e.m.is_type_correct(value));
    }
}
