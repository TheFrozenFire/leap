//! Binders, `fun`, `∀`, arrows, `let` and `have` (Lean's `Elab/Binders.lean`).
use crate::core::Core;
use super::Elab;
use crate::expr::{E, Expr, BI};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// One bound variable: its name, binder info and type syntax.
#[derive(Clone)]
pub struct BinderView {
    pub id: Name,
    pub bi: BI,
    pub ty: Syntax,
}

impl<C: Core> Elab<C> {
    fn binder_ident_name(&mut self, s: &Syntax) -> Name {
        match s.ident_name() {
            Some(n) => n,
            None => {
                // `_`: an inaccessible fresh name.
                self.m.fresh_name("x._@._hyg")
            }
        }
    }

    fn hole(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }

    /// The binder views of a bracketed binder or a bare identifier/hole.
    pub fn binder_views(&mut self, b: &Syntax) -> R<Vec<BinderView>> {
        let k = b.kind();
        if b.is_ident() || k == self.k.hole {
            let id = self.binder_ident_name(b);
            return Ok(vec![BinderView { id, bi: BI::Default, ty: self.hole() }]);
        }
        if k == self.k.type_ascription && (b.arg(1).is_ident() || b.arg(1).kind() == self.k.hole) {
            // `fun (x : T) => …`, parsed as an ascription (Lean's `expandFunBinders`).
            let id = self.binder_ident_name(&b.arg(1));
            let ty = if b.arg(3).nargs() > 0 { b.arg(3).arg(0) } else { self.hole() };
            return Ok(vec![BinderView { id, bi: BI::Default, ty }]);
        }
        let (bi, ids, ty) = if k == self.k.explicit_binder {
            (BI::Default, b.arg(1), b.arg(2))
        } else if k == self.k.implicit_binder {
            (BI::Implicit, b.arg(1), b.arg(2))
        } else if k == self.k.strict_implicit_binder {
            (BI::StrictImplicit, b.arg(1), b.arg(2))
        } else if k == self.k.inst_binder {
            // `[x : C]` or `[C]`.
            let opt = b.arg(1);
            let id = if opt.nargs() > 0 { opt.arg(0).ident_name() } else { None };
            let id = match id {
                Some(n) => n,
                None => self.m.fresh_name("inst._@._hyg"),
            };
            return Ok(vec![BinderView { id, bi: BI::Inst, ty: b.arg(2) }]);
        } else {
            return err(format!("unsupported binder {}", self.m.st().names.display(k)));
        };
        // `ty` is `null(":" T)` or empty.
        let ty = if ty.nargs() >= 2 { ty.arg(1) } else { self.hole() };
        if k == self.k.explicit_binder {
            let dflt = b.arg(3);
            if dflt.nargs() > 0 {
                let d = dflt.arg(0);
                if d.kind() == self.k.binder_tactic {
                    // `(x : T := by tac)`: `autoParam T stx`. The tactic is not run
                    // for binders; its syntax does not matter up to definitional
                    // equality (`autoParam` unfolds to `T`).
                    let ap = self.m.k().auto_param;
                    let missing = self.m.st().names.of("Lean.Syntax.missing");
                    let missing = self.expr_syntax_const(missing);
                    let ty2 = Syntax::node(
                        self.k.app,
                        vec![Syntax::ident(ap), Syntax::node(self.k.null, vec![ty.clone(), missing])],
                    );
                    let mut out = Vec::new();
                    for i in ids.args() {
                        let id = self.binder_ident_name(i);
                        out.push(BinderView { id, bi, ty: ty2.clone() });
                    }
                    return Ok(out);
                }
                if d.kind() == self.k.binder_default {
                    // `(x : T := v)`: an `optParam`.
                    let v = d.arg(1);
                    let opt = self.m.st().names.of("optParam");
                    let ty2 = Syntax::node(
                        self.k.app,
                        vec![Syntax::ident(opt), Syntax::node(self.k.null, vec![ty.clone(), v])],
                    );
                    let mut out = Vec::new();
                    for i in ids.args() {
                        let id = self.binder_ident_name(i);
                        out.push(BinderView { id, bi, ty: ty2.clone() });
                    }
                    return Ok(out);
                }
            }
        }
        let mut out = Vec::new();
        for i in ids.args() {
            let id = self.binder_ident_name(i);
            out.push(BinderView { id, bi, ty: ty.clone() });
        }
        Ok(out)
    }

    /// Elaborate binders, pushing them on the local context; returns the fvars.
    pub fn elab_binders(&mut self, bs: &[Syntax]) -> R<Vec<Expr>> {
        let mut xs = Vec::new();
        for b in bs {
            for v in self.binder_views(b)? {
                let t = self.elab_type(&v.ty)?;
                let x = self.m.push_local(v.id, t, None, v.bi, false);
                xs.push(x);
            }
        }
        Ok(xs)
    }

    pub fn elab_forall(&mut self, stx: &Syntax) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let bs: Vec<Syntax> = stx.arg(1).args().to_vec();
            let xs = self.elab_binders(&bs)?;
            let body = self.elab_type(&stx.arg(4))?;
            self.m.mk_forall(&xs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    pub fn elab_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let d = self.elab_type(&stx.arg(0))?;
        let r = self.elab_type(&stx.arg(2))?;
        let n = self.m.st().names.of("a._@._internal._hyg");
        let n = self.m.st().names.num(n, 0);
        Ok(self.m.st().pi(n, BI::Default, d, r))
    }

    pub fn elab_dep_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let xs = self.elab_binders(&[stx.arg(0)])?;
            let body = self.elab_type(&stx.arg(2))?;
            self.m.mk_forall(&xs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    pub fn elab_fun(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let b = stx.arg(1);
        if b.kind() == self.k.match_alts {
            let e = self.expand_match_alts_into_match(&b, false);
            return self.elab_term(&e, expected, true, true);
        }
        if b.kind() != self.k.basic_fun {
            return err("unsupported fun");
        }
        let binders: Vec<Syntax> = b.arg(0).args().to_vec();
        let opt_ty = b.arg(1);
        let body = b.arg(3);
        // Lean's `expandFunBinders`: pattern binders as variables matched in the body.
        if let Some((binders, body)) = self.expand_fun_binders(&binders, &body)? {
            let bf = Syntax::node(self.k.basic_fun, vec![Syntax::node(self.k.null, binders), opt_ty, b.arg(2), body]);
            let f = Syntax::node(stx.kind(), vec![stx.arg(0), bf]);
            return self.elab_term(&f, expected, true, true);
        }
        // `fun x y : T => b`: the type applies to every binder.
        let mut views = Vec::new();
        for bd in &binders {
            if bd.kind() == self.k.tuple {
                return err("unsupported fun binder pattern");
            }
            let mut vs = self.binder_views(bd)?;
            if opt_ty.nargs() > 0 {
                let t = opt_ty.arg(0).arg(1);
                for v in vs.iter_mut() {
                    v.ty = t.clone();
                }
            }
            views.append(&mut vs);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let mut exp = expected;
            let mut xs = Vec::new();
            for v in views {
                let t = self.elab_type(&v.ty)?;
                // Unify with the expected domain before adding the variable, so
                // that a class-typed binder becomes a local instance.
                let mut body_ty = None;
                if let Some(et) = exp {
                    let et = self.m.instantiate_mvars(et);
                    let et = self.m.whnf(et);
                    if let E::Pi(_, _, d, b2) = self.m.st().get(et) {
                        let d = self.m.consume_type_annotations(d);
                        let _ = self.m.is_def_eq(t, d)?;
                        body_ty = Some(b2);
                    }
                }
                let t = self.m.instantiate_mvars(t);
                let x = self.m.push_local(v.id, t, None, v.bi, false);
                xs.push(x);
                exp = body_ty.map(|b2| self.m.st().instantiate1(b2, x));
            }
            let e = self.elab_ensuring(&body, exp)?;
            self.m.mk_lambda(&xs, e)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `let`/`have` (nondependent when `have`).
    pub fn elab_let(&mut self, stx: &Syntax, expected: Option<Expr>, nondep: bool) -> R<Expr> {
        let decl = stx.arg(2);
        let body = stx.arg(4);
        let d = decl.arg(0);
        if d.kind() == self.k.let_pat_decl {
            if d.arg(1).nargs() > 0 {
                return err("unsupported let pattern with binders");
            }
            self.try_postpone_if_none_or_mvar(expected)?;
            let Some(et) = expected else { return err("let pattern: expected type is not known") };
            // With a type, the value is `(val : type)`.
            let val = if d.arg(2).nargs() > 0 {
                let ty = Syntax::node(self.k.null, vec![d.arg(2).arg(0).arg(1)]);
                Syntax::node(self.k.type_ascription, vec![Syntax::atom("("), d.arg(4), Syntax::atom(":"), ty, Syntax::atom(")")])
            } else {
                d.arg(4)
            };
            let v = self.elab(&val, None)?;
            self.synthesize(super::Postpone::Yes)?;
            let pat = d.arg(0);
            return self.destructure(&pat, v, et, &mut |me, et| me.elab_ensuring(&body, Some(et)));
        }
        if d.kind() != self.k.let_id_decl {
            return err("unsupported let declaration");
        }
        let id_stx = d.arg(0);
        // `letId` holds the identifier or a hygiene placeholder (`this`).
        let id = match id_stx.arg(0).ident_name() {
            Some(n) => n,
            None => self.m.st().names.of("this"),
        };
        let binders: Vec<Syntax> = d.arg(1).args().to_vec();
        let ty_stx = if d.arg(2).nargs() > 0 { d.arg(2).arg(0).arg(1) } else { self.hole() };
        let val_stx = d.arg(4);
        let saved = self.m.lctx();
        let (ty, val) = {
            let r = (|| {
                let xs = self.elab_binders(&binders)?;
                let ty = self.with_synthesize_as(super::Postpone::Partial, |me| me.elab_type(&ty_stx))?;
                let val = self.elab_ensuring(&val_stx, Some(ty))?;
                let val = self.m.mk_lambda(&xs, val)?;
                let ty = self.m.mk_forall(&xs, ty)?;
                Ok((ty, val))
            })();
            self.m.set_lctx(saved);
            r?
        };
        let r = (|| {
            let x = self.m.push_local(id, ty, Some(val), BI::Default, nondep);
            let b = self.elab_ensuring(&body, expected)?;
            let b = self.m.instantiate_mvars(b);
            let xid = self.m.fvar_id(x);
            // A `let` that is always kept (`usedLetOnly := false`).
            let ab = self.m.elim_mvar_deps(&[xid], b)?;
            let ab = self.m.st().abstract_fvars(ab, &[xid]);
            Ok(self.m.st().mk(E::Let(id, ty, val, ab, nondep)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `fun p₁ ... pₙ => b` with anonymous-constructor patterns: binders
    /// whose values are destructured with `casesOn`.
    /// Lean's `expandFunBinders`: each binder that is not a variable binder (a pattern, or a parenthesized term
    /// that is not a sequence of fresh identifiers) becomes `(x✝ : _)`, the body then `match x✝ with | p => body`;
    /// `None` when every binder is a variable binder.
    fn expand_fun_binders(&mut self, binders: &[Syntax], body: &Syntax) -> R<Option<(Vec<Syntax>, Syntax)>> {
        let mut new_binders = Vec::new();
        let mut matches: Vec<(Syntax, Name)> = Vec::new();
        let hole = |me: &Self| Syntax::node(me.k.hole, vec![Syntax::atom("_")]);
        let explicit = |me: &Self, x: Syntax, t: Syntax| {
            Syntax::node(me.k.explicit_binder, vec![
                Syntax::atom("("),
                Syntax::node(me.k.null, vec![x]),
                Syntax::node(me.k.null, vec![Syntax::atom(":"), t]),
                Syntax::node(me.k.null, vec![]),
                Syntax::atom(")"),
            ])
        };
        for bd in binders {
            let k = bd.kind();
            if k == self.k.implicit_binder || k == self.k.strict_implicit_binder || k == self.k.inst_binder || k == self.k.explicit_binder
                || k == self.k.hole || bd.is_ident()
            {
                new_binders.push(bd.clone());
                continue;
            }
            if k == self.k.paren
                && let Some(ids) = self.fun_binder_ids(&bd.arg(1))
                && ids.iter().all(|i| !self.resolves_global(i))
            {
                for i in ids {
                    let h = hole(self);
                    new_binders.push(explicit(self, i, h));
                }
                continue;
            }
            if k == self.k.type_ascription
                && let Some(ids) = self.fun_binder_ids(&bd.arg(1))
            {
                let t = if bd.arg(3).nargs() > 0 { bd.arg(3).arg(0) } else { hole(self) };
                for i in ids {
                    new_binders.push(explicit(self, i, t.clone()));
                }
                continue;
            }
            let x = self.m.fresh_name("x._@._hyg");
            let h = hole(self);
            new_binders.push(explicit(self, Syntax::ident(x), h));
            matches.push((bd.clone(), x));
        }
        if matches.is_empty() {
            return Ok(None);
        }
        let mut body = body.clone();
        for (p, x) in matches.into_iter().rev() {
            body = self.mk_match_one(Syntax::ident(x), p, body);
        }
        Ok(Some((new_binders, body)))
    }

    /// `match d with | p => rhs`.
    pub(super) fn mk_match_one(&mut self, d: Syntax, p: Syntax, rhs: Syntax) -> Syntax {
        let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
        let discr = Syntax::node(self.k.match_discr, vec![null(self, vec![]), d]);
        let alt = Syntax::node(self.k.match_alt, vec![Syntax::atom("|"), null(self, vec![null(self, vec![p])]), Syntax::atom("=>"), rhs]);
        let alts = Syntax::node(self.k.match_alts, vec![null(self, vec![alt])]);
        Syntax::node(self.k.match_, vec![Syntax::atom("match"), null(self, vec![]), null(self, vec![]), null(self, vec![discr]), Syntax::atom("with"), alts])
    }

    /// Lean's `getFunBinderIds?`: the identifiers (or holes) of `x`, `_` or `x y z`.
    fn fun_binder_ids(&self, t: &Syntax) -> Option<Vec<Syntax>> {
        if t.is_ident() || t.kind() == self.k.hole {
            return Some(vec![t.clone()]);
        }
        if t.kind() == self.k.app {
            let mut out = vec![t.arg(0)];
            out.extend(t.arg(1).args().iter().cloned());
            if out.iter().all(|a| a.is_ident() || a.kind() == self.k.hole) {
                return Some(out);
            }
        }
        None
    }

    /// Whether an identifier resolves to a global constant (Lean's `Macro.resolveGlobalName` non-empty).
    fn resolves_global(&mut self, id: &Syntax) -> bool {
        let Some(n) = id.ident_name() else { return false };
        self.resolve_name(n, id.pre(), &[]).is_ok_and(|c| c.iter().any(|(f, _)| matches!(self.m.st_ref().get(*f), E::Const(..))))
    }

    fn destructure_all(&mut self, pats: &[(Syntax, Expr)], et: Expr, body: &Syntax) -> R<Expr> {
        match pats.split_first() {
            None => self.elab_ensuring(body, Some(et)),
            Some(((p, v), rest)) => {
                let rest = rest.to_vec();
                let body = body.clone();
                let v = self.pat_renamed(*v);
                self.destructure(p, v, et, &mut |me, et| me.destructure_all(&rest, et, &body))
            }
        }
    }

    /// `match v with | ⟨x₁, …, xₙ⟩ => k` for a one-constructor type, as `casesOn`.
    pub fn destructure(&mut self, pat: &Syntax, v: Expr, et: Expr, k: &mut dyn FnMut(&mut Self, Expr) -> R<Expr>) -> R<Expr> {
        if pat.is_ident() || pat.kind() == self.k.hole {
            // A variable pattern: bind it.
            let name = match pat.ident_name() {
                Some(n) => n,
                None => self.m.fresh_name("x._@._hyg"),
            };
            let vt = self.m.infer(v)?;
            let saved = self.m.lctx();
            let r = (|| {
                let x = self.m.push_local(name, vt, Some(v), BI::Default, false);
                let b = k(self, et)?;
                let xid = self.m.fvar_id(x);
                let b = self.m.elim_mvar_deps(&[xid], b)?;
                let b = self.m.instantiate_mvars(b);
                let ab = self.m.st().abstract_fvars(b, &[xid]);
                Ok(self.m.st().instantiate1(ab, v))
            })();
            self.m.set_lctx(saved);
            return r;
        }
        if pat.kind() == self.k.paren {
            return self.destructure(&pat.arg(1), v, et, k);
        }
        if !self.is_ctor_pattern(pat) {
            return err("unsupported pattern");
        }
        let vt = self.m.infer(v)?;
        let vt = self.m.instantiate_mvars(vt);
        let vt = self.m.whnf(vt);
        let (h, params) = self.m.st().app_args(vt);
        let E::Const(ind, us) = self.m.st().get(h) else { return err("pattern: inductive type expected") };
        let Some((ctor, nparams, nfields)) = self.m.is_structure_like(ind) else {
            return err("pattern: one-constructor type expected");
        };
        if pat.kind() == self.k.app {
            // `C p₁ … pₙ`: the constructor applied to its explicit fields.
            let head = pat.arg(0).ident_name().unwrap();
            let cands = self.resolve_name(head, pat.arg(0).pre(), &[])?;
            if !cands.iter().any(|(c, fs)| fs.is_empty() && self.m.st().const_name(*c) == Some(ctor)) {
                return err("pattern: constructor of the discriminant's type expected");
            }
        }
        let mut args: Vec<Syntax> = if pat.kind() == self.k.app {
            pat.arg(1).args().to_vec()
        } else {
            pat.arg(1).args().iter().filter(|a| a.atom_val() != Some(",")).cloned().collect()
        };
        if pat.kind() == self.k.anonymous_ctor && args.len() > nfields as usize && nfields > 0 {
            let rest: Vec<Syntax> = args.split_off(nfields as usize - 1);
            let mut inner = Vec::new();
            for (i, r) in rest.into_iter().enumerate() {
                if i > 0 {
                    inner.push(Syntax::atom(","));
                }
                inner.push(r);
            }
            args.push(Syntax::node(self.k.anonymous_ctor, vec![Syntax::atom("⟨"), Syntax::node(self.k.null, inner), Syntax::atom("⟩")]));
        }
        if args.len() != nfields as usize {
            return err("pattern: wrong number of fields");
        }
        let us_v: Vec<crate::level::Level> = self.m.st().lv.list_get(us).to_vec();
        let saved = self.m.lctx();
        let renames = self.pat_renames.len();
        let r = (|| {
            // A variable discriminant generalizes the later variables depending on it (`match`'s
            // `generalizing := true`): the motive quantifies over them, the minor premise
            // reintroduces them and `casesOn` is applied to them.
            let deps: Vec<u32> = match self.m.st().get(v) {
                E::FVar(x) => self.collect_forward_deps(&[x], true).into_iter().skip(1).collect(),
                _ => Vec::new(),
            };
            let dep_fvars: Vec<Expr> = deps.iter().map(|&y| self.m.st().fvar(y)).collect();
            let motive_ty = self.m.mk_forall(&dep_fvars, et)?;
            // The motive, abstracting the discriminant when it is a variable.
            let mn = self.m.fresh_name("x._@._hyg");
            let mx = self.m.push_local_raw(mn, vt, None, BI::Default);
            let mbody = match self.m.st().get(v) {
                E::FVar(_) => self.m.kabstract(motive_ty, v)?,
                _ => et,
            };
            let mbody = if self.m.st().ex.lbr(mbody) > 0 { self.m.st().instantiate1(mbody, mx) } else { mbody };
            let motive = self.m.mk_lambda(&[mx], mbody)?;
            let minor_lctx = self.m.ctx_erase(saved, &deps);
            self.m.set_lctx(minor_lctx);
            // The minor premise.
            let c = self.m.st().cnst(ctor, &us_v);
            let capp = self.m.st().apps(c, &params[..nparams as usize]);
            let mut ct = self.m.infer(capp)?;
            let mut fs = Vec::new();
            for a in &args {
                ct = self.m.whnf(ct);
                let E::Pi(x, bi, d, b) = self.m.st().get(ct) else { return err("pattern: constructor type") };
                let name = match a.ident_name() {
                    Some(n) => n,
                    None => {
                        let _ = x;
                        self.m.fresh_name("x._@._hyg")
                    }
                };
                let f = self.m.push_local(name, d, None, bi, false);
                fs.push((a.clone(), f));
                ct = self.m.st().instantiate1(b, f);
            }
            let mut fvars: Vec<Expr> = fs.iter().map(|(_, f)| *f).collect();
            let ctor_app = self.m.st().apps(capp, &fvars);
            let mut et2 = self.m.st().beta(motive, &[ctor_app]);
            let d_has_val = |me: &mut Self, y: u32| me.m.fdecl(y).val.is_some();
            for &y in &deps {
                let d = self.m.fdecl(y);
                let (name, bi, nondep) = (d.name, d.bi, d.nondep);
                let ny = match self.m.st().get(et2) {
                    E::Pi(_, _, t, b) => {
                        let ny = self.m.push_local(name, t, None, bi, false);
                        et2 = self.m.st().instantiate1(b, ny);
                        fvars.push(ny);
                        ny
                    }
                    E::Let(_, t, val, b, _) => {
                        let ny = self.m.push_local(name, t, Some(val), bi, nondep);
                        et2 = self.m.st().instantiate1(b, ny);
                        fvars.push(ny);
                        ny
                    }
                    // A `let` nothing depends on, which the motive dropped.
                    _ if d_has_val(self, y) => continue,
                    _ => return err("pattern: generalized motive"),
                };
                let old = self.m.st().fvar(y);
                self.pat_renames.push((old, ny));
            }
            let nested: Vec<(Syntax, Expr)> = fs.into_iter().filter(|(a, _)| !a.is_ident() && a.kind() != self.k.hole).collect();
            let inner = if nested.is_empty() { k(self, et2)? } else { self.destructure_nested(&nested, et2, k)? };
            let minor = self.m.mk_lambda(&fvars, inner)?;
            self.m.set_lctx(saved);
            // `@ind.casesOn params motive v minor`.
            let cases = self.m.st().names.str(ind, "casesOn");
            let Some(cinfo) = self.m.find(cases) else { return err("casesOn not found") };
            let n_cases = cinfo.lparams.len();
            let mut cus = Vec::new();
            if n_cases > us_v.len() {
                let mt = self.m.infer(motive_ty)?;
                let mt = self.m.whnf(mt);
                let E::Sort(l) = self.m.st().get(mt) else { return err("motive sort") };
                cus.push(l);
            }
            cus.extend_from_slice(&us_v);
            let cc = self.m.st().cnst(cases, &cus);
            let kept: Vec<u32> = deps
                .iter()
                .copied()
                .filter(|&y| {
                    let d = self.m.fdecl(y);
                    d.val.is_none() || d.nondep
                })
                .collect();
            let args: Vec<Expr> = kept.iter().map(|&y| self.m.st().fvar(y)).collect();
            Ok(self.m.st().apps(cc, &[&params[..nparams as usize], &[motive, v, minor], &args].concat()))
        })();
        self.m.set_lctx(saved);
        self.pat_renames.truncate(renames);
        r
    }

    /// What a pattern variable became after the `casesOn`s that generalized it.
    fn pat_renamed(&self, mut v: Expr) -> Expr {
        while let Some(&(_, n)) = self.pat_renames.iter().rev().find(|(o, _)| *o == v) {
            v = n;
        }
        v
    }

    /// `⟨p₁, …⟩`, or an application of an identifier (a constructor) to patterns.
    fn is_ctor_pattern(&self, pat: &Syntax) -> bool {
        pat.kind() == self.k.anonymous_ctor || (pat.kind() == self.k.app && pat.arg(0).is_ident())
    }

    fn destructure_nested(&mut self, nested: &[(Syntax, Expr)], et: Expr, k: &mut dyn FnMut(&mut Self, Expr) -> R<Expr>) -> R<Expr> {
        match nested.split_first() {
            None => k(self, et),
            Some(((p, v), rest)) => {
                let rest = rest.to_vec();
                let v = self.pat_renamed(*v);
                self.destructure(p, v, et, &mut |me, et| me.destructure_nested(&rest, et, k))
            }
        }
    }

    /// `show T from e` / `show T by tac`.
    /// Lean's `elabShow`: `show T from e` is `have this : T := e; this`, whose type is `T`
    /// structurally (as a `simp` or `rw` argument needs).
    pub fn elab_show(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let from = stx.arg(2);
        if from.kind() != self.k.from_term {
            return err("unsupported show");
        }
        let ty = self.with_synthesize_as(super::Postpone::Yes, |el| {
            let t = el.elab_type(&stx.arg(1))?;
            if let Some(x) = expected {
                el.m.is_def_eq(x, t)?;
            }
            Ok(t)
        })?;
        let v = self.elab_ensuring(&from.arg(1), Some(ty))?;
        let this = self.m.n("this");
        let b = self.m.st().bvar(0);
        Ok(self.m.st().mk(E::Let(this, ty, v, b, true)))
    }

    fn expr_syntax_const(&mut self, c: Name) -> Syntax {
        let e = self.m.st().cnst(c, &[]);
        self.expr_syntax(e)
    }

    fn destructure_all_pub(&mut self, pats: &[(Syntax, Expr)], et: Expr, body: &Syntax) -> R<Expr> {
        self.destructure_all(pats, et, body)
    }
}
