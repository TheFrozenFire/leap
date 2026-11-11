//! Structure instances `{ x := v, .. }` and `{ s with x := v }` (after Lean's `StructInst.lean`).
use crate::core::Core;
use super::Elab;
use super::app::LVal;
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

struct Field {
    name: Name,
    val: Syntax,
}

impl<C: Core> Elab<C> {
    pub fn elab_struct_inst(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        // Sources: `{ s₁, s₂ with ... }`.
        let mut srcs: Vec<Expr> = Vec::new();
        let with = stx.arg(1);
        let src_stx: Vec<Syntax> = if with.nargs() > 0 {
            with.arg(0).args().iter().filter(|a| a.atom_val() != Some(",")).cloned().collect()
        } else {
            Vec::new()
        };
        let mut fields: Vec<Field> = Vec::new();
        for f in stx.arg(2).arg(0).args() {
            if f.kind() != self.k.struct_inst_field {
                continue;
            }
            let lval = f.arg(0);
            let Some(n) = lval.arg(0).ident_name() else { return err("unsupported structure instance field") };
            if lval.arg(1).nargs() > 0 {
                return err("unsupported structure instance field path");
            }
            let n = self.m.st().names.erase_macro_scopes(n);
            let rest = f.arg(1);
            let val = if rest.nargs() == 0 {
                // `{ x }`: the field abbreviation `x := x`.
                lval.arg(0)
            } else {
                self.expand_struct_inst_field(&rest)?
            };
            fields.push(Field { name: n, val });
        }
        let ascr = stx.arg(4);
        let ty = if ascr.nargs() > 0 {
            Some(self.elab_type(&ascr.arg(0).arg(1))?)
        } else {
            expected
        };
        for s in &src_stx {
            let e = self.elab(s, None)?;
            srcs.push(e);
        }
        let ty = match ty {
            Some(t) => t,
            None => {
                if let Some(&s) = srcs.first() {
                    self.m.infer(s)?
                } else {
                    self.try_postpone()?;
                    return err("invalid structure instance: expected type is not known");
                }
            }
        };
        let ty = self.m.instantiate_mvars(ty);
        let wt = self.m.whnf(ty);
        let (h, params) = self.m.st().app_args(wt);
        let E::Const(sname, us) = self.m.st().get(h) else {
            if matches!(self.m.st().get(h), E::MVar(_)) {
                self.try_postpone()?;
            }
            return err("invalid structure instance: expected type is not a structure");
        };
        if !self.m.info().structures.contains_key(&sname) {
            return err("invalid structure instance: not a structure");
        }
        let us: Vec<Level> = self.m.st().lv.list_get(us).to_vec();
        let mut values: Vec<(Name, Expr)> = Vec::new();
        let mut holes: Vec<(Name, Name, Expr)> = Vec::new();
        let e = self.build_struct(sname, &us, &params, &fields, &srcs, &mut values, &mut holes)?;
        self.resolve_defaults(&values, &holes)?;
        let e = self.m.instantiate_mvars(e);
        self.ensure_has_type(Some(ty), e)
    }

    /// Whether field `f` belongs to structure `s` or one of its subobject parents.
    fn struct_has_field(&self, s: Name, f: Name) -> bool {
        let Some(si) = self.m.info().structures.get(&s) else { return false };
        if si.field_names.contains(&f) {
            return true;
        }
        si.fields.iter().any(|fi| fi.subobject.is_some_and(|p| self.struct_has_field(p, f)))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_struct(
        &mut self,
        sname: Name,
        us: &[Level],
        params: &[Expr],
        fields: &[Field],
        srcs: &[Expr],
        values: &mut Vec<(Name, Expr)>,
        holes: &mut Vec<(Name, Name, Expr)>,
    ) -> R<Expr> {
        let si = self.m.info().structures[&sname].clone();
        let Some((ctor, nparams, _)) = self.m.is_structure_like(sname) else { return err("structure expected") };
        let c = self.m.st().cnst(ctor, us);
        let mut e = self.m.st().apps(c, &params[..nparams as usize]);
        let mut ct = self.m.infer(e)?;
        for &fname in &si.field_names {
            ct = self.m.whnf(ct);
            let E::Pi(_, _, raw, b) = self.m.st().get(ct) else { return err("structure constructor type") };
            let d = self.m.consume_type_annotations(raw);
            let fi = si.field(fname).cloned();
            let v = if let Some(f) = fields.iter().find(|f| f.name == fname) {
                let d = self.m.instantiate_mvars(d);
                let d = self.reduce_field_projs(d, &si.resolution_order);
                let v = self.elab(&f.val, Some(d))?;
                self.ensure_has_type(Some(d), v)?
            } else if let Some(parent) = fi.as_ref().and_then(|fi| fi.subobject) {
                let wanted = fields.iter().any(|f| self.struct_has_field(parent, f.name));
                let from_src = srcs.iter().copied().find(|&s| self.source_struct(s) == Some(parent));
                if !wanted && let Some(s) = from_src {
                    s
                } else if !wanted && let Some(v) = self.field_from_sources(srcs, fname)? {
                    self.ensure_has_type(Some(d), v)?
                } else if !wanted && fi.as_ref().is_some_and(|f| f.bi == BI::Inst) {
                    // A class parent none of whose fields are given is an instance argument of the constructor.
                    self.mk_inst_mvar(d)?
                } else {
                    let dt = self.m.whnf(d);
                    let (ph, pparams) = self.m.st().app_args(dt);
                    let E::Const(_, pus) = self.m.st().get(ph) else { return err("parent structure expected") };
                    let pus: Vec<Level> = self.m.st().lv.list_get(pus).to_vec();
                    self.build_struct(parent, &pus, &pparams, fields, srcs, values, holes)?
                }
            } else if let Some(v) = self.field_from_sources(srcs, fname)? {
                self.ensure_has_type(Some(d), v)?
            } else if fi.as_ref().is_some_and(|f| f.bi == BI::Inst) {
                self.mk_inst_mvar(d)?
            } else if let Some(tac) = self.auto_param_tactic(raw) {
                // Lean's `processNoField`: an absent auto-param field is its tactic's block.
                let code = self.eval_syntax_constant(tac)?;
                let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), code]);
                self.elab_by(&by, Some(d))?
            } else {
                let mv = self.m.new_mvar(d, MKind::Natural);
                holes.push((sname, fname, mv));
                mv
            };
            values.push((fname, v));
            e = self.m.st().app(e, v);
            ct = self.m.st().instantiate1(b, v);
        }
        Ok(e)
    }

    fn source_struct(&mut self, s: Expr) -> Option<Name> {
        let t = self.m.infer(s).ok()?;
        let t = self.m.whnf(t);
        self.m.st().head_const(t)
    }

    fn field_from_sources(&mut self, srcs: &[Expr], f: Name) -> R<Option<Expr>> {
        for &s in srcs {
            let Some(sn) = self.source_struct(s) else { continue };
            if self.struct_has_field(sn, f) {
                let v = self.elab_app_lvals_pub(s, vec![LVal::Field(f, Vec::new())])?;
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    /// Fill missing fields from their default-value functions, whose explicit
    /// binders name the fields they depend on.
    fn resolve_defaults(&mut self, values: &[(Name, Expr)], holes: &[(Name, Name, Expr)]) -> R<()> {
        let mut todo: Vec<(Name, Name, Expr)> = holes.to_vec();
        loop {
            let mut progress = false;
            let mut rest = Vec::new();
            for (s, f, mv) in todo {
                let m = self.mvar_id(mv);
                if self.m.is_assigned(m) {
                    progress = true;
                    continue;
                }
                match self.default_value(s, f, values)? {
                    Some(v) => {
                        if self.m.is_def_eq(mv, v)? {
                            progress = true;
                        } else {
                            rest.push((s, f, mv));
                        }
                    }
                    None => rest.push((s, f, mv)),
                }
            }
            if rest.is_empty() {
                return Ok(());
            }
            if !progress {
                let names: Vec<String> = rest.iter().map(|(_, f, _)| self.m.st().names.display(*f)).collect();
                return err(format!("fields missing: {}", names.join(", ")));
            }
            todo = rest;
        }
    }

    fn default_value(&mut self, s: Name, f: Name, values: &[(Name, Expr)]) -> R<Option<Expr>> {
        // The default of the structure or, inherited, of an ancestor.
        let mut order = vec![s];
        if let Some(si) = self.m.info().structures.get(&s) {
            order.extend(si.resolution_order.iter().skip(1).copied());
        }
        let mut found = None;
        for sn in order {
            let Some(si) = self.m.info().structures.get(&sn) else { continue };
            if let Some(fi) = si.field(f) {
                if let Some(d) = fi.default.or(fi.inherited_default)
                    && self.m.find(d).is_some()
                {
                    found = Some(d);
                    break;
                }
            }
        }
        let Some(dfn) = found else { return Ok(None) };
        let c = self.mk_const(dfn, &[])?;
        let E::Const(_, us) = self.m.st().get(c) else { unreachable!() };
        let Some(mut v) = self.m.instantiate_value(dfn, us) else { return Ok(None) };
        loop {
            match self.m.st().get(v) {
                E::Lam(x, bi, d, b) => {
                    let arg = if bi.is_explicit() {
                        match values.iter().rev().find(|(n, _)| *n == x) {
                            Some(&(_, a)) => {
                                let at = self.m.infer(a)?;
                                if !self.m.is_def_eq(at, d)? {
                                    return Ok(None);
                                }
                                a
                            }
                            None => return Ok(None),
                        }
                    } else {
                        self.m.new_mvar(d, MKind::Natural)
                    };
                    v = self.m.st().instantiate1(b, arg);
                }
                _ => return Ok(Some(v)),
            }
        }
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `expandStructInstField` for `x binders* (: T)? decl`: the value `fun binders* => ((v : T))`, `v` the
    /// definition's term or the equations' `match`.
    fn expand_struct_inst_field(&mut self, rest: &Syntax) -> R<Syntax> {
        let decl = rest.arg(2);
        let mut val = if decl.kind() == self.k.struct_inst_field_def {
            if decl.arg(1).nargs() > 0 {
                return err("private structure instance fields are not supported");
            }
            decl.arg(2)
        } else if decl.kind() == self.k.struct_inst_field_eqns {
            if decl.arg(0).nargs() > 0 {
                return err("private structure instance fields are not supported");
            }
            self.expand_match_alts_into_match(&decl.arg(1), false)
        } else {
            return err(format!("unsupported structure instance field {}", self.m.st_ref().names.display(decl.kind())));
        };
        let ty = rest.arg(1);
        if ty.nargs() > 0 {
            let null = |e: &Self, a| Syntax::node(e.k.null, a);
            let t = ty.arg(0).arg(1);
            val = Syntax::node(
                self.k.type_ascription,
                vec![Syntax::atom("("), val, Syntax::atom(":"), null(self, vec![t]), Syntax::atom(")")],
            );
        }
        let binders = rest.arg(0);
        if binders.nargs() > 0 {
            let bf = Syntax::node(
                self.k.basic_fun,
                vec![binders.clone(), Syntax::node(self.k.null, vec![]), Syntax::atom("=>"), val],
            );
            val = Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), bf]);
        }
        Ok(val)
    }
}
