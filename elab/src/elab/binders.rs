//! Binders, `fun`, `∀`, arrows, `let` and `have` (Lean's `Elab/Binders.lean`).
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

impl Elab {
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
            return err(format!("unsupported binder {}", self.m.st.names.display(k)));
        };
        // `ty` is `null(":" T)` or empty.
        let ty = if ty.nargs() >= 2 { ty.arg(1) } else { self.hole() };
        if k == self.k.explicit_binder {
            let dflt = b.arg(3);
            if dflt.nargs() > 0 {
                let d = dflt.arg(0);
                if d.kind() == self.k.binder_tactic {
                    return err("auto-param binders are not supported");
                }
                if d.kind() == self.k.binder_default {
                    // `(x : T := v)`: an `optParam`.
                    let v = d.arg(1);
                    let opt = self.m.st.names.of("optParam");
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
        let saved = self.m.lctx;
        let r = (|| {
            let bs: Vec<Syntax> = stx.arg(1).args().to_vec();
            let xs = self.elab_binders(&bs)?;
            let body = self.elab_type(&stx.arg(4))?;
            self.m.mk_forall(&xs, body)
        })();
        self.m.lctx = saved;
        r
    }

    pub fn elab_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let d = self.elab_type(&stx.arg(0))?;
        let r = self.elab_type(&stx.arg(2))?;
        let n = self.m.st.names.of("a._@._internal._hyg");
        let n = self.m.st.names.num(n, 0);
        Ok(self.m.st.pi(n, BI::Default, d, r))
    }

    pub fn elab_dep_arrow(&mut self, stx: &Syntax) -> R<Expr> {
        let saved = self.m.lctx;
        let r = (|| {
            let xs = self.elab_binders(&[stx.arg(0)])?;
            let body = self.elab_type(&stx.arg(2))?;
            self.m.mk_forall(&xs, body)
        })();
        self.m.lctx = saved;
        r
    }

    pub fn elab_fun(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let b = stx.arg(1);
        if b.kind() != self.k.basic_fun {
            return err("unsupported fun (pattern matching alternatives)");
        }
        let binders: Vec<Syntax> = b.arg(0).args().to_vec();
        let opt_ty = b.arg(1);
        let body = b.arg(3);
        // `fun x y : T => b`: the type applies to every binder.
        let mut views = Vec::new();
        for bd in &binders {
            if bd.kind() == self.k.anonymous_ctor || bd.kind() == self.k.paren && false {
                return err("unsupported fun binder pattern");
            }
            if bd.kind() == self.k.type_ascription || bd.kind() == self.k.tuple {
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
        let saved = self.m.lctx;
        let r = (|| {
            let mut exp = expected;
            let mut xs = Vec::new();
            for v in views {
                let t = self.elab_type(&v.ty)?;
                let x = self.m.push_local(v.id, t, None, v.bi, false);
                xs.push(x);
                if let Some(et) = exp {
                    let et = self.m.instantiate_mvars(et);
                    let et = self.m.whnf(et);
                    match self.m.st.get(et) {
                        E::Pi(_, _, d, b2) => {
                            let d = self.m.consume_type_annotations(d);
                            let _ = self.m.is_def_eq(t, d)?;
                            exp = Some(self.m.st.instantiate1(b2, x));
                        }
                        _ => exp = None,
                    }
                }
            }
            let e = self.elab_ensuring(&body, exp)?;
            self.m.mk_lambda(&xs, e)
        })();
        self.m.lctx = saved;
        r
    }

    /// `let`/`have` (nondependent when `have`).
    pub fn elab_let(&mut self, stx: &Syntax, expected: Option<Expr>, nondep: bool) -> R<Expr> {
        let decl = stx.arg(2);
        let body = stx.arg(4);
        let d = decl.arg(0);
        if d.kind() == self.k.let_pat_decl {
            return err("unsupported let pattern");
        }
        if d.kind() != self.k.let_id_decl {
            return err("unsupported let declaration");
        }
        let id_stx = d.arg(0);
        // `letId` holds the identifier or a hygiene placeholder (`this`).
        let id = match id_stx.arg(0).ident_name() {
            Some(n) => n,
            None => self.m.st.names.of("this"),
        };
        let binders: Vec<Syntax> = d.arg(1).args().to_vec();
        let ty_stx = if d.arg(2).nargs() > 0 { d.arg(2).arg(0).arg(1) } else { self.hole() };
        let val_stx = d.arg(4);
        let saved = self.m.lctx;
        let (ty, val) = {
            let r = (|| {
                let xs = self.elab_binders(&binders)?;
                let ty = self.elab_type(&ty_stx)?;
                self.synthesize(super::Postpone::Partial)?;
                let val = self.elab_ensuring(&val_stx, Some(ty))?;
                let val = self.m.mk_lambda(&xs, val)?;
                let ty = self.m.mk_forall(&xs, ty)?;
                Ok((ty, val))
            })();
            self.m.lctx = saved;
            r?
        };
        let r = (|| {
            let x = self.m.push_local(id, ty, Some(val), BI::Default, nondep);
            let b = self.elab_ensuring(&body, expected)?;
            let b = self.m.instantiate_mvars(b);
            let xid = self.m.fvar_id(x);
            // A `let` that is always kept (`usedLetOnly := false`).
            let ab = self.m.elim_mvar_deps(&[xid], b)?;
            let ab = self.m.st.abstract_fvars(ab, &[xid]);
            Ok(self.m.st.mk(E::Let(id, ty, val, ab, nondep)))
        })();
        self.m.lctx = saved;
        r
    }

    /// `show T from e` / `show T by tac`.
    pub fn elab_show(&mut self, stx: &Syntax, _expected: Option<Expr>) -> R<Expr> {
        let ty = self.elab_type(&stx.arg(1))?;
        let from = stx.arg(2);
        if from.kind() != self.k.from_term {
            return err("unsupported show");
        }
        let v = self.elab_ensuring(&from.arg(1), Some(ty))?;
        // `show T from e` is `(e : T)` up to a `let_fun`; use the ascription.
        Ok(v)
    }

    pub fn _unused(&self) -> Name {
        Name::ANON
    }
}
