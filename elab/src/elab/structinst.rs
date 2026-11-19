//! Structure instances `{ x := v, .. }` and `{ s with x := v }` (after Lean's `StructInst.lean`).
use crate::core::Core;
use super::{Elab, SynthKind};
use super::app::LVal;
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

struct Field {
    name: Name,
    val: FieldVal,
}

/// A field's value: a term, or (Lean's `ExpandedFieldVal.proj`) the field of the parent value given whole as the
/// `i`-th lifted parent.
enum FieldVal {
    Term(Syntax),
    Proj(usize),
    /// A field a parent class's instance gives (`addParentInstanceFields`), taken as it is.
    Inferred(Expr),
}

/// A parent given whole (`toP := e`): its term, elaborated once at the parent's type into `local`, `e` itself when a
/// local, else Lean's lifted implementation-detail local `__P` (`bound`).
struct Lifted {
    stx: Syntax,
    parent: Name,
    local: Option<Expr>,
    bound: bool,
}

/// The structure an instance is built of, its type, and its resolution order (Lean's `structNameSet`: the structures
/// whose projections of constructors field types reduce).
struct Top {
    name: Name,
    ty: Expr,
    order: Vec<Name>,
    use_defaults: bool,
}

impl<C: Core> Elab<C> {
    pub fn elab_struct_inst(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        if let Some(e) = self.expand_non_atomic_sources(stx)? {
            return self.elab(&e, expected);
        }
        // Sources: `{ s₁, s₂ with ... }`.
        let mut srcs: Vec<Expr> = Vec::new();
        let with = stx.arg(1);
        let src_stx: Vec<Syntax> = if with.nargs() > 0 {
            with.arg(0).args().iter().filter(|a| a.atom_val() != Some(",")).cloned().collect()
        } else {
            Vec::new()
        };
        // `isModifyOp?`: a lone field `[i]… := v` updates the one source at index `i` (`elabModifyOp`).
        let field_stxs: Vec<Syntax> = stx.arg(2).arg(0).args().iter().filter(|f| f.kind() == self.k.struct_inst_field).cloned().collect();
        if let Some(f) = field_stxs.iter().find(|f| f.arg(0).arg(0).kind() == self.k.struct_inst_array_ref) {
            if field_stxs.len() > 1 {
                return err("invalid {...} notation, can't mix field and `[..]` at a given level");
            }
            let f = f.clone();
            return self.elab_modify_op(stx, &f, &src_stx, expected);
        }
        let mut fields: Vec<Field> = Vec::new();
        // `expandFields`: a field `a.b… := v` is part of the nested field `a`, the instance `{ … with b… := v }`.
        let mut nested: Vec<(Name, Vec<Syntax>)> = Vec::new();
        for f in stx.arg(2).arg(0).args() {
            if f.kind() != self.k.struct_inst_field {
                continue;
            }
            let lval = f.arg(0);
            let Some(n) = lval.arg(0).ident_name() else { return err("unsupported structure instance field") };
            let n = self.m.st().names.erase_macro_scopes(n);
            let parts = self.m.st_ref().names.parts(n);
            if parts.len() == 1 && lval.arg(1).nargs() > 0 {
                // `a[i]… := v` or `a.b… := v` written as a path: part of the nested field `a`, its rest the subfield's.
                let comps = lval.arg(1).args().to_vec();
                let first = if comps[0].kind() == self.k.struct_inst_array_ref { comps[0].clone() } else { comps[0].arg(1) };
                let sub_lval = Syntax::node(lval.kind(), vec![first, Syntax::node(self.k.null, comps[1..].to_vec())]);
                let mut args = f.args().to_vec();
                args[0] = sub_lval;
                let sub = Syntax::node(f.kind(), args);
                if fields.iter().any(|g| g.name == n) && !nested.iter().any(|(h, _)| *h == n) {
                    return err(format!("field `{}` has already been specified", self.m.st_ref().names.display(n)));
                }
                match nested.iter_mut().find(|(h, _)| *h == n) {
                    Some((_, subs)) => subs.push(sub),
                    None => {
                        nested.push((n, vec![sub]));
                        fields.push(Field { name: n, val: FieldVal::Term(Syntax::missing()) });
                    }
                }
                continue;
            }
            if parts.len() > 1 {
                let names = &mut self.m.st().names;
                let head = names.mk(Name::ANON, parts[0]);
                let rest = parts[1..].iter().fold(Name::ANON, |acc, &p| names.mk(acc, p));
                let lval = Syntax::node(lval.kind(), vec![Syntax::ident(rest), lval.arg(1)]);
                let mut args = f.args().to_vec();
                args[0] = lval;
                let sub = Syntax::node(f.kind(), args);
                if fields.iter().any(|g| g.name == head) && !nested.iter().any(|(h, _)| *h == head) {
                    return err(format!("field `{}` has already been specified", self.m.st_ref().names.display(head)));
                }
                match nested.iter_mut().find(|(h, _)| *h == head) {
                    Some((_, subs)) => subs.push(sub),
                    None => {
                        nested.push((head, vec![sub]));
                        fields.push(Field { name: head, val: FieldVal::Term(Syntax::missing()) });
                    }
                }
                continue;
            }
            if fields.iter().any(|g| g.name == n) {
                return err(format!("field `{}` has already been specified", self.m.st_ref().names.display(n)));
            }
            let rest = f.arg(1);
            let val = if rest.nargs() == 0 {
                // `{ x }`: the field abbreviation `x := x`.
                lval.arg(0)
            } else {
                self.expand_struct_inst_field(&rest)?
            };
            fields.push(Field { name: n, val: FieldVal::Term(val) });
        }
        // `{ … : T }` (`expandStructInstExpectedType`'s `({ … } : T)`): the instance of type `T`.
        let ascr = stx.arg(4);
        let ty = if ascr.nargs() > 0 {
            Some(self.elab_type(&ascr.arg(1))?)
        } else {
            expected
        };
        for s in &src_stx {
            let e = self.elab(s, None)?;
            srcs.push(e);
        }
        let (sname, sty) = self.struct_inst_name(ty, &srcs)?;
        // `processField` of a nested field: the instance of its subfields over the sources' projections to it
        // (`addSourceFields`: the sources that have the field), with the instance's ellipsis.
        for (head, subs) in nested {
            let mut src_stxs = Vec::new();
            for (s, &e) in src_stx.iter().zip(&srcs) {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t);
                let has = match self.m.st_ref().get(self.m.st_ref().app_fn(t)) {
                    E::Const(sn, _) => self.flat_fields(sn).contains(&head),
                    _ => false,
                };
                if has {
                    let proj = Syntax::node(self.k.proj, vec![s.clone(), Syntax::atom("."), Syntax::ident(head)]);
                    src_stxs.push(Syntax::node(self.k.explicit, vec![Syntax::atom("@"), proj]));
                }
            }
            let null = self.m.n("null");
            let sep = |xs: Vec<Syntax>| xs.into_iter().enumerate().flat_map(|(i, x)| (i > 0).then(|| Syntax::atom(",")).into_iter().chain([x])).collect::<Vec<_>>();
            let with = if src_stxs.is_empty() {
                Syntax::node(null, Vec::new())
            } else {
                Syntax::node(null, vec![Syntax::node(null, sep(src_stxs)), Syntax::atom("with")])
            };
            let fields_kind = stx.arg(2).kind();
            let sub_fields = Syntax::node(fields_kind, vec![Syntax::node(null, sep(subs))]);
            let inst = Syntax::node(self.k.struct_inst, vec![Syntax::atom("{"), with, sub_fields, stx.arg(3), Syntax::node(null, Vec::new()), Syntax::atom("}")]);
            let f = fields.iter_mut().find(|g| g.name == head).expect("the nested field");
            f.val = FieldVal::Term(inst);
        }
        // `..`: fields without a value or default are left as metavariables (`unsynthesizedAsMVars`).
        let ellipsis = stx.arg(3).arg(0).nargs() > 0;
        // `withSynthesize (postpone := .yes)`: the fields' pending problems are synthesized here, the enclosing ones
        // are not.
        self.with_synthesize_partial(|me| me.elab_struct_inst_view(fields, &srcs, sname, sty, ty, false, ellipsis))
    }

    /// Lean's `elabModifyOp`: `{ src with [i] rest := v }` is `src.modifyOp (idx := i) (fun s => v')`, `v'` being `v`
    /// without `rest`, else `{ s with rest := v }`.
    fn elab_modify_op(&mut self, stx: &Syntax, field: &Syntax, srcs: &[Syntax], expected: Option<Expr>) -> R<Expr> {
        if srcs.len() != 1 {
            return err("invalid {...} notation, exactly one explicit source is required when using '[<index>] := <value>' update notation");
        }
        if stx.arg(3).arg(0).nargs() > 0 {
            return err("invalid {...} notation, '[<index>] := <value>' update notation does not support ellipsis");
        }
        let null = self.k.null;
        let lval = field.arg(0);
        let idx = lval.arg(0).arg(1);
        let rest = lval.arg(1);
        let s = Syntax::ident(self.macro_scoped("s"));
        let val = if rest.nargs() == 0 {
            self.expand_struct_inst_field(&field.arg(1))?
        } else {
            let comps = rest.args().to_vec();
            let first = if comps[0].kind() == self.k.struct_inst_array_ref { comps[0].clone() } else { comps[0].arg(1) };
            let mut args = field.args().to_vec();
            args[0] = Syntax::node(lval.kind(), vec![first, Syntax::node(null, comps[1..].to_vec())]);
            let val_field = Syntax::node(field.kind(), args);
            let with = Syntax::node(null, vec![Syntax::node(null, vec![s.clone()]), Syntax::atom("with")]);
            let fields = Syntax::node(stx.arg(2).kind(), vec![Syntax::node(null, vec![val_field])]);
            let mut inst = stx.args().to_vec();
            inst[1] = with;
            inst[2] = fields;
            Syntax::node(stx.kind(), inst)
        };
        let modify_op = self.m.n("modifyOp");
        let fn_ = Syntax::node(self.k.proj, vec![srcs[0].clone(), Syntax::atom("."), Syntax::ident(modify_op)]);
        let idx_name = self.m.n("idx");
        let named = Syntax::node(self.k.named_argument, vec![Syntax::atom("("), Syntax::ident(idx_name), Syntax::atom(":="), idx, Syntax::atom(")")]);
        let basic = Syntax::node(self.k.basic_fun, vec![Syntax::node(null, vec![s]), Syntax::node(null, vec![]), Syntax::atom("=>"), val]);
        let fun = Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), basic]);
        let app = Syntax::node(self.k.app, vec![fn_, Syntax::node(null, vec![named, fun])]);
        self.elab(&app, expected)
    }

    /// Lean's `getStructName`: postponed while the expected type is unknown, then the structure of the expected type
    /// (`Some` of it in whnf), else that of the first source (`useSource`).
    fn struct_inst_name(&mut self, expected: Option<Expr>, srcs: &[Expr]) -> R<(Name, Option<Expr>)> {
        let expected = expected.map(|t| self.m.instantiate_mvars(t));
        match expected {
            None => self.try_postpone()?,
            Some(t) => {
                let w = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.whnf(t));
                if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(w)), E::MVar(_)) {
                    self.try_postpone()?;
                }
            }
        }
        if let Some(t) = expected {
            let w = self.m.whnf(t);
            if let E::Const(c, _) = self.m.st_ref().get(self.m.st_ref().app_fn(w)) {
                if !self.m.info().structures.contains_key(&c) {
                    return err(format!("invalid {{...}} notation, structure type expected\n  {}", self.show(w)));
                }
                return Ok((c, Some(w)));
            }
        }
        if let Some(&src) = srcs.first() {
            let t = self.m.infer(src)?;
            let t = self.m.whnf(t);
            return match self.m.st_ref().get(self.m.st_ref().app_fn(t)) {
                E::Const(c, _) if self.m.info().structures.contains_key(&c) => Ok((c, None)),
                _ => err(format!("invalid {{...}} notation, source type is not of the form (C ...)\n  {}", self.show(t))),
            };
        }
        match expected {
            Some(t) if !matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) => {
                err(format!("invalid {{...}} notation, expected type is not of the form (C ...)\n  {}", self.show(t)))
            }
            _ => err("invalid {...} notation, expected type is not known"),
        }
    }

    /// Lean's `elabStructInstDefault` (`struct_inst_default%`): the instance of the expected type with no fields
    /// given, each field from its default value or else from `Inhabited`.
    pub(super) fn elab_struct_inst_default(&mut self, ty: Expr) -> R<Expr> {
        let ty = self.m.instantiate_mvars(ty);
        let w = self.m.whnf(ty);
        let h = self.m.st().app_fn(w);
        let E::Const(sname, _) = self.m.st().get(h) else {
            if matches!(self.m.st().get(h), E::MVar(_)) {
                self.try_postpone()?;
            }
            return err("invalid structure instance: expected type is not a structure");
        };
        if !self.m.info().structures.contains_key(&sname) {
            return err("invalid structure instance: not a structure");
        }
        self.with_synthesize_partial(|me| me.elab_struct_inst_view(Vec::new(), &[], sname, Some(w), Some(ty), true, false))
    }

    /// Lean's `elabStructInstView` of the instance of structure `sname`, of the structure type `sty` when known, with
    /// `fields` and sources `srcs`, at the type `expected`; `use_inhabited` lets the fields without a value or
    /// default, and the parents, come from `Inhabited`.
    fn elab_struct_inst_view(&mut self, mut fields: Vec<Field>, srcs: &[Expr], sname: Name, sty: Option<Expr>, expected: Option<Expr>, use_inhabited: bool, ellipsis: bool) -> R<Expr> {
        let (us, params, wt) = self.ctor_header(sname, sty)?;
        let (fields_expanded, mut lifted) = self.expand_parent_fields(sname, fields)?;
        fields = fields_expanded;
        // Patterns bind omitted fields instead of taking defaults or filling them from instances.
        let use_defaults = !self.in_pattern || use_inhabited;
        if use_defaults {
            for (n, e) in self.parent_instance_fields(sname, wt, &fields, srcs, use_inhabited)? {
                fields.push(Field { name: n, val: FieldVal::Inferred(e) });
            }
        }
        let mut values: Vec<(Name, Expr)> = Vec::new();
        let mut holes: Vec<(Name, Name, Expr)> = Vec::new();
        let lctx = self.m.lctx();
        let r = (|| {
            let order = self.m.info().structures.get(&sname).map(|si| si.resolution_order.clone()).unwrap_or_default();
            let top = Top { name: sname, ty: wt, order, use_defaults };
            let e = self.build_struct(&top, sname, &us, &params, &fields, srcs, &mut values, &mut holes, &mut lifted)?;
            self.resolve_defaults(&top, &us, &params, &values, &holes, use_inhabited, ellipsis)?;
            // `finalize`: the constructors compacted, for the structure and its parents; the lifted parents bound
            // (substituted in a pattern).
            let structs = self.m.info().structures.get(&sname).map(|si| si.resolution_order.clone()).unwrap_or_default();
            let e = self.eta_struct_reduce(e, &structs)?;
            let e = self.m.instantiate_mvars(e);
            let ids: Vec<u32> = lifted.iter().filter(|l| l.bound).filter_map(|l| l.local).map(|x| self.m.fvar_id(x)).collect();
            let e = if self.in_pattern {
                let vals: Vec<Expr> = ids.iter().map(|&id| self.m.fdecl(id).val.expect("a lifted parent's value")).collect();
                let ab = self.m.st().abstract_fvars(e, &ids);
                self.m.st().instantiate_rev(ab, &vals)
            } else {
                self.m.mk_let_fvars(&ids, e, true)?
            };
            self.ensure_has_type(expected, e)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// Lean's `mkCtorHeader`: the constructor's universe levels and parameters as fresh metavariables (the
    /// instance-implicit ones synthetic), the structure type over them unified with the expected type `wt` when
    /// known, and the instance parameters synthesized. Returns the levels, the parameters and the structure type.
    fn ctor_header(&mut self, sname: Name, wt: Option<Expr>) -> R<(Vec<Level>, Vec<Expr>, Expr)> {
        let Some((ctor, nparams, _)) = self.m.is_structure_like(sname) else { return err("structure expected") };
        let Some((lps, cty)) = self.m.find(ctor).map(|k| (k.lparams.clone(), k.ty)) else { return err("unknown constructor") };
        let us: Vec<Level> = lps.iter().map(|_| self.m.new_lmvar()).collect();
        let mut t = self.m.st().instantiate_lparams(cty, &lps, &us);
        let mut params = Vec::with_capacity(nparams as usize);
        let mut insts = Vec::new();
        for _ in 0..nparams {
            let E::Pi(_, bi, d, b) = self.m.st().get(t) else { return err("unexpected constructor type") };
            let mv = if bi == BI::Inst {
                let mv = self.m.new_mvar(d, MKind::Synthetic);
                insts.push(self.mvar_id(mv));
                mv
            } else {
                self.m.new_mvar(d, MKind::Natural)
            };
            params.push(mv);
            t = self.m.st().instantiate1(b, mv);
        }
        let c = self.m.st().cnst(sname, &us);
        let sty = self.m.st().apps(c, &params);
        if let Some(wt) = wt {
            let _ = self.m.is_def_eq(wt, sty)?;
        }
        for m in insts {
            if !self.synth_inst_core(m)? {
                self.register(m, SynthKind::TypeClass);
            }
        }
        let us = us.into_iter().map(|u| self.m.instantiate_level(u)).collect();
        let params = params.into_iter().map(|p| self.m.instantiate_mvars(p)).collect();
        let sty = self.m.instantiate_mvars(sty);
        Ok((us, params, sty))
    }

    /// Lean's `normalizeExpr` of a field's type: the lifted parents' locals unfolded in its propositions
    /// (`zetaDeltaImplDetailsInProps`), the projections of constructors of the instance's structures reduced, then
    /// their constructors compacted.
    fn normalize_field_type(&mut self, d: Expr, top: &Top, lifted: &[Lifted]) -> R<Expr> {
        let d = self.m.instantiate_mvars(d);
        let ids: Vec<u32> = lifted.iter().filter(|l| l.bound).filter_map(|l| l.local).map(|x| self.m.fvar_id(x)).collect();
        let lctx = self.m.lctx();
        let d = self.zeta_lifted_in_props(d, &ids);
        self.m.set_lctx(lctx);
        let d = self.reduce_field_projs(d?, &top.order);
        self.eta_struct_reduce(d, &top.order)
    }

    /// `zetaDeltaImplDetailsInProps`: in each proposition within `e`, the locals `ids` replaced by their values
    /// (themselves unfolded).
    fn zeta_lifted_in_props(&mut self, e: Expr, ids: &[u32]) -> R<Expr> {
        if ids.is_empty() || !self.fvars_of(e).iter().any(|x| ids.contains(x)) {
            return Ok(e);
        }
        if self.m.is_prop(e) {
            let mut e = e;
            while self.fvars_of(e).iter().any(|x| ids.contains(x)) {
                let vals: Vec<Expr> = ids.iter().map(|&id| {
                    let v = self.m.fdecl(id).val.expect("a lifted parent's value");
                    self.m.instantiate_mvars(v)
                }).collect();
                let ab = self.m.st().abstract_fvars(e, ids);
                e = self.m.st().instantiate_rev(ab, &vals);
            }
            return Ok(e);
        }
        Ok(match self.m.st().get(e) {
            E::App(f, a) => {
                let f = self.zeta_lifted_in_props(f, ids)?;
                let a = self.zeta_lifted_in_props(a, ids)?;
                self.m.st().app(f, a)
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                let pi = matches!(self.m.st().get(e), E::Pi(..));
                let t = self.zeta_lifted_in_props(t, ids)?;
                let y = self.m.push_local(x, t, None, bi, false);
                let b = self.m.st().instantiate1(b, y);
                let b = self.zeta_lifted_in_props(b, ids)?;
                let yid = self.m.fvar_id(y);
                let b = self.m.st().abstract_fvars(b, &[yid]);
                if pi { self.m.st().pi(x, bi, t, b) } else { self.m.st().lam(x, bi, t, b) }
            }
            E::MData(kv, x) => {
                let x = self.zeta_lifted_in_props(x, ids)?;
                self.m.st().mk(E::MData(kv, x))
            }
            E::Proj(sn, i, x) => {
                let x = self.zeta_lifted_in_props(x, ids)?;
                self.m.st().mk(E::Proj(sn, i, x))
            }
            _ => e,
        })
    }

    /// Lean's `findParentProjStruct?`: the parent whose projection `name` ends, of `s` or else of its ancestors in
    /// order.
    fn find_parent_proj_struct(&self, s: Name, name: Name, seen: &mut Vec<Name>) -> Option<Name> {
        if seen.contains(&s) {
            return None;
        }
        let parents = self.m.info().structures.get(&s).map(|si| si.parents.clone()).unwrap_or_default();
        let names = &self.m.st_ref().names;
        if let Some(pi) = parents.iter().find(|pi| names.last_str(pi.proj_fn).is_some() && names.last_str(pi.proj_fn) == names.last_str(name)) {
            return Some(pi.struct_name);
        }
        seen.push(s);
        parents.iter().find_map(|pi| self.find_parent_proj_struct(pi.struct_name, name, seen))
    }

    /// Lean's `expandParentFields`: a parent field `toP := e` as each of `P`'s flattened fields, the projection of
    /// `e` elaborated once; a field given twice is an error.
    fn expand_parent_fields(&mut self, sname: Name, fields: Vec<Field>) -> R<(Vec<Field>, Vec<Lifted>)> {
        let mut out: Vec<Field> = Vec::new();
        let mut lifted = Vec::new();
        for f in fields {
            let parent = self.find_parent_proj_struct(sname, f.name, &mut Vec::new());
            let (Some(parent), FieldVal::Term(stx)) = (parent, &f.val) else {
                out.push(f);
                continue;
            };
            let i = lifted.len();
            lifted.push(Lifted { stx: stx.clone(), parent, local: None, bound: false });
            for pf in self.flat_fields(parent) {
                if out.iter().any(|g| g.name == pf) {
                    let names = &self.m.st_ref().names;
                    return err(format!("field `{}` from structure `{}` has already been specified", names.display(f.name), names.display(parent)));
                }
                out.push(Field { name: pf, val: FieldVal::Proj(i) });
            }
        }
        Ok((out, lifted))
    }

    /// The lifted parent `i`'s local, elaborating its term at the parent's type (Lean's `getParentStructType`) the
    /// first time.
    fn lifted_local(&mut self, top: &Top, lifted: &mut [Lifted], i: usize) -> R<Expr> {
        if let Some(x) = lifted[i].local {
            return Ok(x);
        }
        let parent = lifted[i].parent;
        let Some(pt) = self.parent_struct_type(top.name, parent, top.ty)? else {
            let names = &self.m.st_ref().names;
            return err(format!("cannot compute the type of parent `{}` of `{}`", names.display(parent), names.display(top.name)));
        };
        let stx = lifted[i].stx.clone();
        let v = self.elab(&stx, Some(pt))?;
        let v = self.ensure_has_type(Some(pt), v)?;
        let v = self.m.instantiate_mvars(v);
        let x = if matches!(self.m.st_ref().get(v), E::FVar(_)) {
            v
        } else {
            let last = self.m.st_ref().names.last_str(self.m.st_ref().names.erase_macro_scopes(parent)).map(|s| s.to_string());
            let n = self.macro_scoped(&match last { Some(s) => format!("__{s}"), None => "__psrc".to_string() });
            lifted[i].bound = true;
            // `withExistingLocalDecls` adds the implementation-detail parent without a local instance.
            let x = self.m.push_local_raw(n, pt, Some(v), BI::Default);
            let id = self.m.fvar_id(x);
            self.m.set_impl_detail(id);
            x
        };
        lifted[i].local = Some(x);
        Ok(x)
    }

    /// The instance of a class parent subobject of type `d`: synthesized now, or an instance metavariable when the
    /// type is not known yet (a metavariable for a term in it; universe metavariables don't keep the search from
    /// answering); `None` when there is none.
    fn parent_instance(&mut self, d: Expr) -> R<Option<Expr>> {
        let d = self.m.instantiate_mvars(d);
        if self.m.st_ref().ex.has_mvar(d) {
            return Ok(Some(self.mk_inst_mvar(d)?));
        }
        self.m.synth_instance(d)
    }

    /// Lean's `expandNonAtomicExplicitSources`: a source that is not a local (or is a function) bound first,
    /// `let __src := s; { __src, … with … }`, so that the fields taken from it project a local.
    fn expand_non_atomic_sources(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let with = stx.arg(1);
        if with.nargs() == 0 {
            return Ok(None);
        }
        let sources = with.arg(0);
        for (i, src) in sources.args().iter().enumerate() {
            if src.atom_val().is_some() || self.is_suitable_local_source(src)? {
                continue;
            }
            let x = Syntax::ident(self.m.fresh_name("__src._@._hyg"));
            let mut srcs = sources.args().to_vec();
            srcs[i] = x.clone();
            let mut with_args = with.args().to_vec();
            with_args[0] = Syntax::node(sources.kind(), srcs);
            let mut args = stx.args().to_vec();
            args[1] = Syntax::node(with.kind(), with_args);
            let body = Syntax::node(stx.kind(), args);
            let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
            let id_decl = Syntax::node(
                self.k.let_id_decl,
                vec![Syntax::node(self.k.let_id, vec![x]), null(self, vec![]), null(self, vec![]), Syntax::atom(":="), src.clone()],
            );
            let decl = Syntax::node(self.k.let_decl, vec![id_decl]);
            return Ok(Some(Syntax::node(self.k.let_, vec![Syntax::atom("let"), null(self, vec![]), decl, Syntax::atom(";"), body])));
        }
        Ok(None)
    }

    /// `isSuitableLocalIdent`: a local variable that is not a function.
    fn is_suitable_local_source(&mut self, src: &Syntax) -> R<bool> {
        let Some(n) = src.ident_name() else { return Ok(false) };
        let Some((x, fs)) = self.resolve_local(n) else { return Ok(false) };
        if !fs.is_empty() {
            return Ok(false);
        }
        let t = self.m.infer(x)?;
        let t = self.m.whnf(t);
        Ok(!matches!(self.m.st_ref().get(t), E::Pi(..)))
    }

    /// Lean's `getStructureFieldsFlattened (includeSubobjectFields := false)`: the fields of `s`, those of its
    /// subobject parents in their place.
    pub(super) fn flat_fields(&self, s: Name) -> Vec<Name> {
        let Some(si) = self.m.info().structures.get(&s) else { return Vec::new() };
        let mut out = Vec::new();
        for &f in &si.field_names {
            match si.field(f).and_then(|fi| fi.subobject) {
                Some(p) => out.extend(self.flat_fields(p)),
                None => out.push(f),
            }
        }
        out
    }

    /// The parent `p` of an instance of `ty` (the structure type `s params`), as Lean's `getParentStructType?` computes
    /// it: the parent projections from `s` to `p` applied to a local of type `ty`; `None` when the type mentions the
    /// local or unknowns.
    fn parent_struct_type(&mut self, s: Name, p: Name, ty: Expr) -> R<Option<Expr>> {
        // The path of parent projections, breadth first.
        let mut paths: Vec<(Name, Vec<(Name, Name)>)> = vec![(s, Vec::new())];
        let mut path = None;
        let mut i = 0;
        while i < paths.len() && path.is_none() {
            let (cur, pth) = paths[i].clone();
            i += 1;
            let Some(si) = self.m.info().structures.get(&cur).cloned() else { continue };
            for pi in &si.parents {
                let mut q = pth.clone();
                q.push((cur, pi.proj_fn));
                if pi.struct_name == p {
                    path = Some(q);
                    break;
                }
                paths.push((pi.struct_name, q));
            }
        }
        let Some(path) = path else { return Ok(None) };
        let lctx = self.m.lctx();
        let r = (|| {
            let xn = self.m.n("self");
            let x = self.m.push_local(xn, ty, None, BI::Default, false);
            let xid = self.m.fvar_id(x);
            let mut e = x;
            for (owner, proj) in path {
                let Some((_, nparams, _)) = self.m.is_structure_like(owner) else { return Ok(None) };
                let Some((lps, pty)) = self.m.find(proj).map(|k| (k.lparams.clone(), k.ty)) else { return Ok(None) };
                let us: Vec<Level> = lps.iter().map(|_| self.m.new_lmvar()).collect();
                let mut t = self.m.st().instantiate_lparams(pty, &lps, &us);
                let mut f = self.m.st().cnst(proj, &us);
                // The structure's parameters, then the structure itself.
                for k in 0..=nparams {
                    let tw = self.m.whnf(t);
                    let E::Pi(_, _, d, b) = self.m.st_ref().get(tw) else { return Ok(None) };
                    let a = if k < nparams {
                        self.m.new_mvar(d, MKind::Natural)
                    } else {
                        let et = self.m.infer(e)?;
                        if !self.m.is_def_eq(d, et)? {
                            return Ok(None);
                        }
                        e
                    };
                    f = self.m.st().app(f, a);
                    t = self.m.st().instantiate1(b, a);
                }
                e = f;
            }
            let pt = self.m.infer(e)?;
            let pt = self.m.instantiate_mvars(pt);
            if self.m.st_ref().ex.has_any_mvar(pt) || self.fvars_of(pt).contains(&xid) {
                return Ok(None);
            }
            Ok(Some(pt))
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// Lean's `addParentInstanceFields`: for each parent class in resolution order whose fields are all missing and
    /// one of them still unfilled, the fields of a synthesized instance of it.
    fn parent_instance_fields(&mut self, s: Name, ty: Expr, fields: &[Field], srcs: &[Expr], use_inhabited: bool) -> R<Vec<(Name, Expr)>> {
        let all = self.flat_fields(s);
        // The fields given, explicitly or by a source (Lean adds the sources' fields first, `addSourceFields`).
        let given: Vec<Name> = all.iter().copied()
            .filter(|&f| fields.iter().any(|g| g.name == f) || self.sources_provide(srcs, f))
            .collect();
        if all.iter().all(|f| given.contains(f)) {
            return Ok(Vec::new());
        }
        let Some(si) = self.m.info().structures.get(&s).cloned() else { return Ok(Vec::new()) };
        let parents: Vec<Name> =
            si.resolution_order.iter().copied().filter(|&p| p != s && (use_inhabited || self.m.info().classes.contains_key(&p))).collect();
        let allowed: Vec<Name> = all.iter().copied().filter(|f| !given.contains(f)).collect();
        let mut remaining = allowed.clone();
        let mut out: Vec<(Name, Expr)> = Vec::new();
        for p in parents {
            let pfields = self.flat_fields(p);
            if !(remaining.iter().any(|f| pfields.contains(f)) && pfields.iter().all(|f| allowed.contains(f))) {
                continue;
            }
            let Some(pty) = self.parent_struct_type(s, p, ty)? else { continue };
            let saved = self.m.save();
            // `trySynthParent`: the class instance, or with `use_inhabited` the `Inhabited` default.
            let mut inst = None;
            if self.m.info().classes.contains_key(&p) {
                inst = self.m.synth_instance(pty)?;
            }
            if inst.is_none() && use_inhabited {
                inst = self.mk_default(pty).ok();
            }
            let Some(inst) = inst else {
                self.m.restore(saved);
                continue;
            };
            let r = (|| {
                let mut got = Vec::new();
                for &f in &pfields {
                    // `mkProjection` and `normalizeExpr`.
                    let v = self.mk_projection(inst, f)?;
                    let v = self.m.instantiate_mvars(v);
                    let v = self.reduce_field_projs(v, &si.resolution_order);
                    let v = self.eta_struct_reduce(v, &si.resolution_order)?;
                    match out.iter().find(|(n, _)| *n == f).map(|(_, e)| *e) {
                        Some(prev) => {
                            if !self.m.is_def_eq(v, prev)? {
                                return err("parent field not definitionally equal to the overlapping field");
                            }
                        }
                        None => got.push((f, v)),
                    }
                }
                Ok(got)
            })();
            match r {
                Ok(got) => {
                    out.extend(got);
                    remaining.retain(|f| !pfields.contains(f));
                }
                Err(_) => self.m.restore(saved),
            }
        }
        Ok(out)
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
        top: &Top,
        sname: Name,
        us: &[Level],
        params: &[Expr],
        fields: &[Field],
        srcs: &[Expr],
        values: &mut Vec<(Name, Expr)>,
        holes: &mut Vec<(Name, Name, Expr)>,
        lifted: &mut Vec<Lifted>,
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
                let d = self.normalize_field_type(d, top, lifted)?;
                match f.val {
                    FieldVal::Term(ref stx) => {
                        let stx = stx.clone();
                        let v = self.elab(&stx, Some(d))?;
                        self.ensure_has_type(Some(d), v)?
                    }
                    // `loop`'s inferred field: its type defeq to the field's.
                    FieldVal::Inferred(v) => {
                        let vt = self.m.infer(v)?;
                        if !self.m.is_def_eq(d, vt)? {
                            let names = &self.m.st_ref().names;
                            return err(format!("field `{}` inferred from a parent class has a type other than the field's", names.display(fname)));
                        }
                        v
                    }
                    FieldVal::Proj(i) => {
                        let x = self.lifted_local(top, lifted, i)?;
                        let e = self.mk_projection(x, fname)?;
                        let et = self.m.infer(e)?;
                        if !self.m.is_def_eq(et, d)? {
                            let names = &self.m.st_ref().names;
                            return err(format!("type of field `{}` from structure `{}` does not match", names.display(fname), names.display(lifted[i].parent)));
                        }
                        e
                    }
                }
            } else if let Some(parent) = fi.as_ref().and_then(|fi| fi.subobject) {
                let wanted = fields.iter().any(|f| self.struct_has_field(parent, f.name));
                // The whole parent from a source of its type, when that source is the first to provide each of its
                // fields (Lean's `addSourceFields` takes every missing field from the first source providing it).
                let from_src = srcs.iter().copied().find(|&s| self.source_struct(s) == Some(parent));
                let from_src = match from_src {
                    Some(s) => {
                        let firsts: Vec<Option<Expr>> = self.flat_fields(parent).into_iter().map(|f| {
                            srcs.iter().copied().find(|&t| self.source_struct(t).is_some_and(|tn| self.struct_has_field(tn, f)))
                        }).collect();
                        firsts.iter().all(|t| *t == Some(s)).then_some(s)
                    }
                    None => None,
                };
                let whole = if !wanted && let Some(s) = from_src {
                    Some(s)
                } else if !wanted && let Some(v) = self.field_from_sources(srcs, fname)? {
                    Some(self.ensure_has_type(Some(d), v)?)
                } else if !wanted
                    && top.use_defaults
                    && fi.as_ref().is_some_and(|f| f.bi == BI::Inst)
                    && !self.flat_fields(parent).into_iter().any(|f| self.sources_provide(srcs, f))
                    && let Some(v) = self.parent_instance(d)?
                {
                    // A class parent none of whose fields are given, explicitly or by a source, is its instance, when
                    // there is one; otherwise its fields take their defaults (Lean's flat constructor).
                    Some(v)
                } else {
                    None
                };
                if let Some(v) = whole {
                    // Lean's field map has every flattened field: those of a whole parent are its projections
                    // (`mkProjection`, normalized), which the default-value functions read.
                    for pf in self.flat_fields(parent) {
                        if values.iter().all(|(n, _)| *n != pf) {
                            let proj = self.mk_projection(v, pf)?;
                            let proj = self.reduce_field_projs(proj, &top.order);
                            values.push((pf, proj));
                        }
                    }
                    v
                } else {
                    let dt = self.m.whnf(d);
                    let (ph, pparams) = self.m.st().app_args(dt);
                    let E::Const(_, pus) = self.m.st().get(ph) else { return err("parent structure expected") };
                    let pus: Vec<Level> = self.m.st().lv.list_get(pus).to_vec();
                    self.build_struct(top, parent, &pus, &pparams, fields, srcs, values, holes, lifted)?
                }
            } else if let Some(v) = self.field_from_sources(srcs, fname)? {
                self.ensure_has_type(Some(d), v)?
            } else if top.use_defaults && fi.as_ref().is_some_and(|f| f.bi == BI::Inst) {
                let d = self.normalize_field_type(d, top, lifted)?;
                self.mk_inst_mvar(d)?
            } else if top.use_defaults && let Some(tac) = self.auto_param_tactic(raw) {
                // Lean's `processNoField`: an absent auto-param field is its tactic's block.
                let code = self.eval_syntax_constant(tac)?;
                let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), code]);
                let d = self.normalize_field_type(d, top, lifted)?;
                self.mk_tactic_mvar(&by, d, false)
            } else {
                let d = self.normalize_field_type(d, top, lifted)?;
                let mv = self.m.new_mvar(d, MKind::Natural);
                holes.push((sname, fname, mv));
                mv
            };
            values.push((fname, v));
            e = self.m.st().app(e, v);
            // `instantiateBetaRevRange`: the later fields' types with this value, its applications beta-reduced.
            ct = self.m.instantiate_beta_rev(b, &[v]);
        }
        Ok(e)
    }

    fn source_struct(&mut self, s: Expr) -> Option<Name> {
        let t = self.m.infer(s).ok()?;
        let t = self.m.whnf(t);
        self.m.st().head_const(t)
    }

    /// Whether one of the sources provides field `f`.
    fn sources_provide(&mut self, srcs: &[Expr], f: Name) -> bool {
        srcs.iter().any(|&s| self.source_struct(s).is_some_and(|sn| self.struct_has_field(sn, f)))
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
    fn resolve_defaults(&mut self, top: &Top, us: &[Level], params: &[Expr], values: &[(Name, Expr)], holes: &[(Name, Name, Expr)], use_inhabited: bool, ellipsis: bool) -> R<()> {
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
                let mut v = if top.use_defaults { self.default_value(top.name, us, params, f, values, holes)? } else { None };
                // `getFieldDefaultValueUsingInhabited`.
                if v.is_none() && use_inhabited {
                    let t = self.m.mdecl(m).ty;
                    let t = self.m.instantiate_mvars(t);
                    let saved = self.m.save();
                    match self.mk_default(t) {
                        Ok(d) => v = Some(d),
                        Err(_) => self.m.restore(saved),
                    }
                }
                match v {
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
                if ellipsis {
                    return Ok(());
                }
                let names: Vec<String> = rest.iter().map(|(_, f, _)| self.m.st().names.display(*f)).collect();
                return err(format!("fields missing: {}", names.join(", ")));
            }
            todo = rest;
        }
    }

    /// The value of field `x` in Lean's `fieldMap` once it is known; `None` while it is a hole (the default using it
    /// is not ready). A hole stands as its metavariable, as in Lean's `fieldMap`, so that the applications of it in a
    /// default value are beta-reduced when it is instantiated.
    fn field_value(&mut self, x: Name, values: &[(Name, Expr)], holes: &[(Name, Name, Expr)]) -> R<Option<Expr>> {
        if let Some(&(_, a)) = values.iter().rev().find(|(n, _)| *n == x) {
            if let Some(&(_, _, mv)) = holes.iter().find(|(_, f, _)| *f == x) {
                let m = self.mvar_id(mv);
                if !self.m.is_assigned(m) {
                    return Ok(None);
                }
                return Ok(Some(mv));
            }
            return Ok(Some(self.m.instantiate_mvars(a)));
        }
        Ok(None)
    }

    /// Lean's `getFieldDefaultValue?` for field `f` of the structure `top` being built (levels `us`, parameters
    /// `params`): its effective default function (`getEffectiveDefaultFnForField?`, `top.f._default` or
    /// `top.f._inherited_default`) instantiated with them (`instantiateStructDefaultValueFn?`), then with the fields
    /// its binders name.
    fn default_value(&mut self, top: Name, us: &[Level], params: &[Expr], f: Name, values: &[(Name, Expr)], holes: &[(Name, Name, Expr)]) -> R<Option<Expr>> {
        let tf = self.m.st().names.append(top, f);
        let dflt = self.m.st().names.str(tf, "_default");
        let inherited = self.m.st().names.str(tf, "_inherited_default");
        let Some(dfn) = [dflt, inherited].into_iter().find(|&n| self.m.find(n).is_some()) else { return Ok(None) };
        let c = self.m.st().cnst(dfn, us);
        let E::Const(_, us) = self.m.st().get(c) else { unreachable!() };
        let Some(mut v) = self.m.instantiate_value(dfn, us) else { return Ok(None) };
        for &p in params {
            let E::Lam(_, _, _, b) = self.m.st().get(v) else { return Ok(None) };
            v = self.m.st().instantiate1(b, p);
        }
        loop {
            match self.m.st().get(v) {
                E::Lam(x, _, d, b) => {
                    let Some(a) = self.field_value(x, values, holes)? else { return Ok(None) };
                    let at = self.m.infer(a)?;
                    if !self.m.is_def_eq(at, d)? {
                        return Ok(None);
                    }
                    v = self.m.st().instantiate1(b, a);
                }
                // The `id` the structure command wraps a default value in (`instantiateStructDefaultValueFn?`).
                _ => {
                    let (f, args) = self.m.st_ref().app_args(v);
                    if args.len() == 2 && self.m.st_ref().const_name(f) == Some(self.m.k().id) {
                        return Ok(Some(args[1]));
                    }
                    return Ok(Some(v));
                }
            }
        }
    }
}

impl<C: Core> Elab<C> {
    /// Lean's builtin macros of `structInst`, the latest first: `expandStructInstFields` (each field that is an
    /// abbreviation or has binders, a type, equations or `private` written `x := v`), else
    /// `expandStructInstExpectedType` (`{ … : T }` as `({ … } : T)`); `None` when neither applies.
    pub(in crate::elab) fn struct_inst_macro(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let fields_stx = stx.arg(2);
        let list = fields_stx.arg(0);
        let mut changed = false;
        let mut args = Vec::new();
        for f in list.args() {
            if f.kind() != self.k.struct_inst_field {
                args.push(f.clone());
                continue;
            }
            let rest = f.arg(1);
            let expanded = rest.nargs() > 0
                && rest.arg(0).nargs() == 0
                && rest.arg(1).nargs() == 0
                && rest.arg(2).kind() == self.k.struct_inst_field_def
                && rest.arg(2).arg(1).nargs() == 0;
            if expanded {
                args.push(f.clone());
                continue;
            }
            let val = if rest.nargs() == 0 {
                // An abbreviation `{ x }`.
                let id = f.arg(0).arg(0);
                if !id.is_ident() || f.arg(0).arg(1).nargs() > 0 {
                    return err("unsupported structure instance field abbreviation, expecting identifier");
                }
                id
            } else {
                self.expand_struct_inst_field(&rest)?
            };
            let null = |e: &Self, a: Vec<Syntax>| Syntax::node(e.k.null, a);
            let def = Syntax::node(self.k.struct_inst_field_def, vec![Syntax::atom(":="), null(self, vec![]), val]);
            let decl = null(self, vec![null(self, vec![]), null(self, vec![]), def]);
            args.push(Syntax::node(f.kind(), vec![f.arg(0), decl]));
            changed = true;
        }
        if changed {
            let list = Syntax::node(list.kind(), args);
            let mut fs = fields_stx.args().to_vec();
            fs[0] = list;
            let mut out = stx.args().to_vec();
            out[2] = Syntax::node(fields_stx.kind(), fs);
            return Ok(Some(Syntax::node(stx.kind(), out)));
        }
        let ascr = stx.arg(4);
        if ascr.nargs() == 0 {
            return Ok(None);
        }
        let mut out = stx.args().to_vec();
        out[4] = Syntax::node(self.k.null, vec![]);
        let inner = Syntax::node(stx.kind(), out);
        Ok(Some(self.stx(
            r#"(Lean.Parser.Term.typeAscription (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) $e ":" (null $t) ")")"#,
            &[("e", super::stx_tmpl::Bind::One(inner)), ("t", super::stx_tmpl::Bind::One(ascr.arg(1)))],
        )))
    }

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

impl<C: Core> Elab<C> {
    /// Lean's `etaStructReduce` (`finalize`'s constructor compaction): every `S.mk params x.1 … x.n` in `e`, `n > 0`
    /// and `S` among `structs`, replaced by `x`, inside out (`Meta.transform`'s `post`).
    pub(super) fn eta_struct_reduce(&mut self, e: Expr, structs: &[Name]) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let saved = self.m.lctx();
        let r = self.eta_struct_reduce_go(e, structs);
        self.m.set_lctx(saved);
        r
    }

    fn eta_struct_reduce_go(&mut self, e: Expr, structs: &[Name]) -> R<Expr> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let f2 = self.eta_struct_reduce_go(f, structs)?;
                let mut args2 = Vec::with_capacity(args.len());
                for &a in &args {
                    args2.push(self.eta_struct_reduce_go(a, structs)?);
                }
                let e2 = if f2 == f && args2 == args { e } else { self.m.st().apps(f2, &args2) };
                Ok(self.eta_struct(e2, structs)?.unwrap_or(e2))
            }
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let pi = matches!(self.m.st_ref().get(e), E::Pi(..));
                let d = self.eta_struct_reduce_go(d, structs)?;
                let xv = self.m.push_local(x, d, None, bi, false);
                let b = self.m.st().instantiate1(b, xv);
                let b = self.eta_struct_reduce_go(b, structs)?;
                if pi { self.m.mk_forall(&[xv], b) } else { self.m.mk_lambda(&[xv], b) }
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.eta_struct_reduce_go(t, structs)?;
                let v = self.eta_struct_reduce_go(v, structs)?;
                let xv = self.m.push_local(x, t, Some(v), BI::Default, nd);
                let b = self.m.st().instantiate1(b, xv);
                let b = self.eta_struct_reduce_go(b, structs)?;
                let id = self.m.fvar_id(xv);
                let b = self.m.st().abstract_fvars(b, &[id]);
                Ok(self.m.st().mk(E::Let(x, t, v, b, nd)))
            }
            E::MData(kv, b) => {
                let b = self.eta_struct_reduce_go(b, structs)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.eta_struct_reduce_go(b, structs)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            _ => Ok(e),
        }
    }

    /// Lean's `etaStruct?`: `x` for `S.mk params x.1 … x.n`, `n > 0` and `S` among `structs`, each `x.i` a native
    /// projection or a projection function application with the same parameters.
    fn eta_struct(&mut self, e: Expr, structs: &[Name]) -> R<Option<Expr>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(ctor, _) = self.m.st_ref().get(f) else { return Ok(None) };
        let Some(crate::env::Kind::Ctor { induct, nparams, nfields, .. }) = self.m.find(ctor).map(|k| k.kind.clone()) else { return Ok(None) };
        let (np, nf) = (nparams as usize, nfields as usize);
        if !structs.contains(&induct) || nf == 0 || args.len() != np + nf {
            return Ok(None);
        }
        let args = args.to_vec();
        let params = &args[..np];
        let Some(x) = self.projected_expr(ctor, induct, params, 0, args[np], None)? else { return Ok(None) };
        for i in 1..nf {
            match self.projected_expr(ctor, induct, params, i, args[np + i], Some(x))? {
                Some(y) if y == x => {}
                _ => return Ok(None),
            }
        }
        Ok(Some(x))
    }

    /// `etaStruct?`'s `getProjectedExpr`: the object `e` projects as field `idx` of `ctor` with parameters `params`
    /// (and `x`, when given).
    fn projected_expr(&mut self, ctor: Name, induct: Name, params: &[Expr], idx: usize, e: Expr, x: Option<Expr>) -> R<Option<Expr>> {
        if let E::Proj(s, i, y) = self.m.st_ref().get(e) {
            if i as usize == idx && s == induct && x.is_none_or(|x| x == y) {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t);
                let ps = self.m.st_ref().app_args(t).1.to_vec();
                if self.same_params(params, &ps) {
                    return Ok(Some(y));
                }
            }
            return Ok(None);
        }
        let (h, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        if let E::Const(fname, _) = self.m.st_ref().get(h)
            && let Some(pi) = self.m.info().projections.get(&fname).copied()
            && pi.ctor == ctor
            && pi.i as usize == idx
            && args.len() == pi.nparams as usize + 1
        {
            let y = *args.last().unwrap();
            if x.is_none_or(|x| x == y) && self.same_params(params, &args[..args.len() - 1]) {
                return Ok(Some(y));
            }
        }
        Ok(None)
    }

    /// `etaStruct?`'s `sameParams`: pairwise definitionally equal, at a new metavariable context depth.
    fn same_params(&mut self, a: &[Expr], b: &[Expr]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(&p, &q)| self.m.new_depth(|m| m.is_def_eq(p, q).unwrap_or(false)))
    }
}
