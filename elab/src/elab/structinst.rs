//! Structure instances `{ x := v, .. }` and `{ s with x := v }` (after Lean's `StructInst.lean`).
use crate::core::Core;
use super::{Elab, SynthKind};
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{Ex, MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

struct Field {
    name: Name,
    val: FieldVal,
}

/// The source of a flattened field in Lean's structure instance notation.
enum FieldVal {
    Term(Syntax),
    /// Project the field from the lifted parent at this index.
    Proj(usize),
    /// Project the field from this explicit source local.
    Source(Expr),
}

/// A parent given whole (`toP := e`): its term, elaborated once at the parent's type into `local`, `e` itself when a
/// local, else Lean's lifted implementation-detail local `__P`.
struct Lifted {
    stx: Syntax,
    parent: Name,
    local: Option<Expr>,
}

/// The structure an instance is built of, its type, and its resolution order (Lean's `structNameSet`: the structures
/// whose projections of constructors field types reduce).
struct Top {
    stx: Syntax,
    name: Name,
    ty: Expr,
    order: Vec<Name>,
    use_defaults: bool,
}

/// The flat constructor and its telescope after applying the structure parameters.
struct CtorHeader {
    ty: Expr,
    value: Expr,
    fields_ty: Expr,
    levels: Vec<Level>,
    params: Vec<Expr>,
}

/// The unapplied field names of a default function record its dependencies even when a field
/// has a metavariable as its current value.
pub(super) struct FieldDefault {
    pub(super) value: Expr,
    dependencies: Vec<Name>,
}

struct OmittedField {
    name: Name,
    value: Expr,
    ty: Expr,
    required: bool,
}

struct PendingField {
    field: OmittedField,
    default: Option<FieldDefault>,
}

impl<C: Core> Elab<C> {
    pub fn elab_struct_inst(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        if let Some(e) = self.expand_non_atomic_sources(stx)? {
            return self.with_macro_expansion_info(stx, &e, |me| me.elab(&e, expected));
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
        // `{ … : T }` (`expandStructInstExpectedType`'s `({ … } : T)`): the instance of type `T`.
        let ascr = stx.arg(4);
        let ty = if ascr.nargs() > 0 {
            Some(self.elab_type(&ascr.arg(1))?)
        } else {
            expected
        };
        for s in &src_stx {
            let e = self.elab(s, None)?;
            let ty = self.m.infer(e)?;
            let ty = self.m.whnf(ty);
            self.try_postpone_if_mvar(ty)?;
            srcs.push(e);
        }
        let (sname, sty) = self.struct_inst_name(ty, &srcs)?;
        let mut fields: Vec<Field> = Vec::new();
        // `expandFields`: a field `a.b… := v` is part of the nested field `a`, the instance `{ … with b… := v }`.
        let mut nested: Vec<(Name, Vec<Syntax>)> = Vec::new();
        for f in &field_stxs {
            let lval = f.arg(0);
            let head = lval.arg(0);
            if f.arg(1).nargs() == 0 && (!head.is_ident() || lval.arg(1).nargs() != 0) {
                return err("unsupported structure instance field abbreviation, expecting identifier");
            }
            let n = if let Some(n) = head.ident_name() {
                self.m.st().names.erase_macro_scopes(n)
            } else if head.kind() == self.k.field_idx {
                let index = head.arg(0).atom_val().and_then(|s| s.parse::<usize>().ok());
                if index == Some(0) {
                    return err("invalid field index, index must be greater than 0");
                }
                let fields = &self.m.info().structures[&sname].field_names;
                let Some(&n) = index.and_then(|i| fields.get(i - 1)) else {
                    return err(format!("invalid field index, structure `{}` has only {} fields", self.m.st_ref().names.display(sname), fields.len()));
                };
                n
            } else {
                return err("unexpected structure syntax");
            };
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
        self.with_synthesize_partial(|me| me.elab_struct_inst_view(stx, fields, &srcs, sname, sty, ty, false, ellipsis))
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
    pub(super) fn elab_struct_inst_default(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let (name, ty) = self.struct_inst_name(expected, &[])?;
        self.with_synthesize_partial(|me| me.elab_struct_inst_view(stx, Vec::new(), &[], name, ty, expected, true, false))
    }

    /// Lean's `elabStructInstView` of the instance of structure `sname`, of the structure type `sty` when known, with
    /// `fields` and sources `srcs`, at the type `expected`; `use_inhabited` lets the fields without a value or
    /// default, and the parents, come from `Inhabited`.
    fn elab_struct_inst_view(&mut self, stx: &Syntax, mut fields: Vec<Field>, srcs: &[Expr], sname: Name, sty: Option<Expr>, expected: Option<Expr>, use_inhabited: bool, ellipsis: bool) -> R<Expr> {
        let header = self.ctor_header(sname, sty)?;
        let (fields_expanded, mut lifted) = self.expand_parent_fields(sname, fields)?;
        fields = fields_expanded;
        self.add_source_fields(sname, srcs, &mut fields)?;
        // Patterns bind omitted fields instead of taking defaults or filling them from instances.
        let use_defaults = !self.in_pattern || use_inhabited;
        let order = self.m.info().structures[&sname].resolution_order.clone();
        let top = Top { stx: stx.clone(), name: sname, ty: header.ty, order, use_defaults };
        let fields: FxHashMap<_, _> = fields.into_iter().map(|f| (f.name, f.val)).collect();
        let mut values = if use_defaults {
            self.parent_instance_fields(&top, &fields, use_inhabited)?
        } else {
            FxHashMap::default()
        };
        let mut omitted = Vec::new();
        let lctx = self.m.lctx();
        let r = (|| {
            let (e, ids) = self.build_struct(&top, &header, &fields, &mut values, &mut omitted, &mut lifted)?;
            self.resolve_defaults(&top, &header, &values, omitted, use_inhabited, ellipsis)?;
            // `finalize`: the constructors compacted, for the structure and its parents; the lifted parents bound
            // (substituted in a pattern).
            let e = self.eta_struct_reduce(e, &top.order)?;
            let e = self.m.instantiate_mvars(e);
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

    /// Lean's `mkCtorHeader`: apply the flat constructor to fresh parameters, unify the structure with its
    /// expected type, and synthesize the instance parameters before elaborating its fields.
    fn ctor_header(&mut self, sname: Name, wt: Option<Expr>) -> R<CtorHeader> {
        let Some((ctor, nparams, _)) = self.m.one_ctor_induct(sname) else { return err("structure expected") };
        let flat = self.m.st().names.str(ctor, "_flat_ctor");
        let Some((lps, cty)) = self.m.find(flat).map(|k| (k.lparams.clone(), k.ty)) else { return err("unknown flat constructor") };
        let us: Vec<Level> = lps.iter().map(|_| self.m.new_lmvar()).collect();
        let mut t = self.m.st().instantiate_lparams(cty, &lps, &us);
        let mut params = Vec::with_capacity(nparams as usize);
        let mut insts = Vec::new();
        for _ in 0..nparams {
            let E::Pi(_, bi, d, b) = self.m.st().get(t) else { return err("unexpected constructor type") };
            let d = self.m.instantiate_beta_rev(d, &params);
            let mv = if bi == BI::Inst {
                let mv = self.m.new_mvar(d, MKind::Synthetic);
                insts.push(self.mvar_id(mv));
                mv
            } else {
                self.m.new_mvar(d, MKind::Natural)
            };
            params.push(mv);
            t = b;
        }
        let t = self.m.instantiate_beta_rev(t, &params);
        let c = self.m.st().cnst(sname, &us);
        let sty = self.m.st().apps(c, &params);
        if let Some(wt) = wt {
            let _ = self.m.is_def_eq(wt, sty)?;
        }
        let levels = self.m.st().lv.list(&us);
        let Some(value) = self.m.instantiate_value(flat, levels) else { return err("flat constructor has no body") };
        let value = self.m.st().beta(value, &params);
        for m in insts {
            if !self.synth_inst_core(m)? {
                self.register(m, SynthKind::TypeClass);
            }
        }
        Ok(CtorHeader { ty: sty, value, fields_ty: t, levels: us, params })
    }

    /// Lean's `normalizeExpr`: unfold implementation-detail lets in propositions, reduce field projections,
    /// and compact constructors.
    fn normalize_field_type(&mut self, d: Expr, top: &Top) -> R<Expr> {
        let d = self.m.instantiate_mvars(d);
        let lctx = self.m.lctx();
        let d = if self.m.st_ref().has_fvar(d) {
            let mut ids = Vec::new();
            let mut ctx = lctx;
            while let Some((prev, x)) = self.m.ctx_tail(ctx) {
                let decl = self.m.fdecl(x);
                if decl.impl_detail && decl.val.is_some() { ids.push(x); }
                ctx = prev;
            }
            let result = self.zeta_impl_details_in_props(d, &ids);
            self.m.set_lctx(lctx);
            result?
        } else { d };
        let d = self.reduce_field_projs(d, &top.order);
        self.eta_struct_reduce(d, &top.order)
    }

    /// `zetaDeltaImplDetailsInProps`. Visit the let declarations newest first so unfolding a value also
    /// unfolds any earlier implementation-detail locals it uses.
    fn zeta_impl_details_in_props(&mut self, e: Expr, ids: &[u32]) -> R<Expr> {
        if !ids.iter().any(|&id| self.m.st().contains_fvar(e, id)) {
            return Ok(e);
        }
        if self.m.is_prop(e) {
            let mut e = e;
            for &id in ids {
                let val = self.m.fdecl(id).val.expect("implementation-detail let");
                let val = self.m.instantiate_mvars(val);
                e = self.zeta_delta_fvar(e, id, val, &mut Default::default());
            }
            return Ok(e);
        }
        Ok(match self.m.st().get(e) {
            E::App(f, a) => {
                let f = self.zeta_impl_details_in_props(f, ids)?;
                let a = self.zeta_impl_details_in_props(a, ids)?;
                self.m.st().app(f, a)
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                let pi = matches!(self.m.st().get(e), E::Pi(..));
                let t = self.zeta_impl_details_in_props(t, ids)?;
                let y = self.m.push_local(x, t, None, bi, false);
                let b = self.m.st().instantiate1(b, y);
                let b = self.zeta_impl_details_in_props(b, ids)?;
                let yid = self.m.fvar_id(y);
                let b = self.m.st().abstract_fvars(b, &[yid]);
                if pi { self.m.st().pi(x, bi, t, b) } else { self.m.st().lam(x, bi, t, b) }
            }
            E::Let(n, t, v, b, nd) => {
                let t = self.zeta_impl_details_in_props(t, ids)?;
                let v = self.zeta_impl_details_in_props(v, ids)?;
                let x = self.m.push_local(n, t, Some(v), BI::Default, nd);
                let b = self.m.st().instantiate1(b, x);
                let b = self.zeta_impl_details_in_props(b, ids)?;
                let id = self.m.fvar_id(x);
                let b = self.m.st().abstract_fvars(b, &[id]);
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::MData(kv, x) => {
                let x = self.zeta_impl_details_in_props(x, ids)?;
                self.m.st().mk(E::MData(kv, x))
            }
            E::Proj(sn, i, x) => {
                let x = self.zeta_impl_details_in_props(x, ids)?;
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
            lifted.push(Lifted { stx: stx.clone(), parent, local: None });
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
    fn lifted_local(&mut self, top: &Top, parent_field: &mut Lifted, bound: &mut Vec<u32>, values: &FxHashMap<Name, Expr>) -> R<Expr> {
        if let Some(x) = parent_field.local {
            return Ok(x);
        }
        let parent = parent_field.parent;
        let pt = match self.struct_inst_parent_type(top, parent, values)? {
            Some(pt) => pt,
            None => {
                let c = self.const_fresh(parent);
                let ty = self.m.infer(c)?;
                let (params, _, _) = self.meta_telescope_reducing(ty);
                self.m.st().apps(c, &params)
            }
        };
        let stx = parent_field.stx.clone();
        let v = self.elab(&stx, Some(pt))?;
        let v = self.ensure_has_type(Some(pt), v)?;
        let v = self.m.instantiate_mvars(v);
        let x = if matches!(self.m.st_ref().get(v), E::FVar(_)) {
            v
        } else {
            let last = self.m.st_ref().names.last_str(self.m.st_ref().names.erase_macro_scopes(parent)).map(|s| s.to_string());
            let n = self.macro_scoped(&match last { Some(s) => format!("__{s}"), None => "__psrc".to_string() });
            // `withExistingLocalDecls` adds the implementation-detail parent without a local instance.
            let x = self.m.push_local_raw(n, pt, Some(v), BI::Default);
            let id = self.m.fvar_id(x);
            self.m.set_impl_detail(id);
            bound.push(id);
            x
        };
        parent_field.local = Some(x);
        Ok(x)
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

    /// `getParentStructType?` reduces parent projections of `self` using the fields already inferred by the
    /// structure instance. A parent can depend on a preceding subobject, as `OrderTop` depends on `LE`.
    fn struct_inst_parent_type(&mut self, top: &Top, parent: Name, fields: &FxHashMap<Name, Expr>) -> R<Option<Expr>> {
        self.parent_struct_type(top.name, parent, top.ty, |me, x, ty| {
            let ty = me.normalize_field_type(ty, top)?;
            let ty = me.reduce_self_projs(ty, x, top, fields)?;
            me.normalize_field_type(ty, top)
        })
    }

    fn reduce_self_projs(&mut self, ty: Expr, x: Expr, top: &Top, fields: &FxHashMap<Name, Expr>) -> R<Expr> {
        let saved = self.m.lctx();
        let r = self.map_struct_expr(ty, &mut |me, e| {
            if !me.m.st_ref().has_fvar(e) { return Ok(Some(e)); }
            let Some(parent) = me.self_subobject(e, x, &top.order) else { return Ok(None) };
            let Some(values) = me.flat_fields(parent).iter()
                .map(|f| fields.get(f).copied()).collect::<Option<Vec<_>>>() else {
                return Ok(Some(e));
            };
            let t = me.m.infer(e)?;
            let t = me.m.whnf(t);
            let (h, params) = me.m.st_ref().app_args(t);
            let E::Const(_, us) = me.m.st_ref().get(h) else { return Ok(Some(e)) };
            let Some((ctor, np, _)) = me.m.one_ctor_induct(parent) else { return Ok(Some(e)) };
            if params.len() != np as usize { return Ok(Some(e)); }
            let flat = me.m.st().names.str(ctor, "_flat_ctor");
            let Some(val) = me.m.instantiate_value(flat, us) else { return err("parent has no flat constructor") };
            let mut args = Vec::with_capacity(params.len() + values.len());
            for p in params {
                let p = me.normalize_field_type(p, top)?;
                args.push(me.reduce_self_projs(p, x, top, fields)?);
            }
            args.extend(values);
            Ok(Some(me.m.st().beta(val, &args)))
        }, &mut |_, e| Ok(e));
        self.m.set_lctx(saved);
        r
    }

    /// The outer parent of a chain of saturated subobject projections rooted at `self`.
    fn self_subobject(&self, mut e: Expr, x: Expr, structs: &[Name]) -> Option<Name> {
        let mut parent = None;
        while e != x {
            let E::App(_, major) = self.m.st_ref().get(e) else { return None };
            let (head, args) = self.m.st_ref().app_args(e);
            let proj = self.m.st_ref().const_name(head)?;
            let info = self.m.info().projections.get(&proj)?;
            if args.len() != info.nparams as usize + 1 { return None; }
            let crate::env::Kind::Ctor { induct, .. } = self.m.find(info.ctor)?.kind else { return None };
            if !structs.contains(&induct) { return None; }
            let sub = self.m.info().structures.get(&induct)?.fields.iter().find(|f| f.proj_fn == proj)?.subobject?;
            parent.get_or_insert(sub);
            e = major;
        }
        parent
    }

    /// Lean's `addParentInstanceFields`: for each parent class in resolution order whose fields are all missing and
    /// one of them still unfilled, the fields of a synthesized instance of it.
    fn parent_instance_fields(&mut self, top: &Top, fields: &FxHashMap<Name, FieldVal>, use_inhabited: bool) -> R<FxHashMap<Name, Expr>> {
        let allowed: FxHashSet<_> = self.flat_fields(top.name).into_iter().filter(|n| !fields.contains_key(n)).collect();
        let mut values = FxHashMap::default();
        if allowed.is_empty() { return Ok(values); }
        let mut parents: std::collections::VecDeque<_> = top.order.iter().copied()
            .filter(|&p| p != top.name && (use_inhabited || self.m.info().classes.contains_key(&p)))
            .map(|p| (p, self.flat_fields(p))).collect();
        let mut remaining = allowed.clone();
        let mut deferred = Vec::new();
        while let Some((parent, names)) = parents.pop_front() {
            if !names.iter().any(|n| remaining.contains(n)) || !names.iter().all(|n| allowed.contains(n)) { continue; }
            let Some(ty) = self.struct_inst_parent_type(top, parent, &values)? else {
                deferred.push((parent, names));
                continue;
            };
            let instance = match self.synth_struct_parent(parent, ty, use_inhabited) {
                Ok(Some(value)) => value,
                Ok(None) => continue,
                Err(Ex::Stuck) => {
                    deferred.push((parent, names));
                    continue;
                }
                Err(e) => return Err(e),
            };
            let saved = self.save_elab();
            let new_fields: R<Option<Vec<(Name, Expr)>>> = (|| {
                let mut added = Vec::new();
                for &name in &names {
                    let proj = self.mk_projection(instance, name)?;
                    let proj = self.normalize_field_type(proj, top)?;
                    if let Some(&existing) = values.get(&name) {
                        let ty = self.m.infer(proj)?;
                        let existing_ty = self.m.infer(existing)?;
                        if !self.m.is_def_eq(ty, existing_ty)? || !self.m.is_def_eq(proj, existing)? {
                            return Ok(None);
                        }
                    } else {
                        added.push((name, proj));
                    }
                }
                Ok(Some(added))
            })();
            match new_fields {
                Ok(Some(added)) => {
                    values.extend(added);
                    for n in &names { remaining.remove(n); }
                    while let Some(p) = deferred.pop() { parents.push_front(p); }
                }
                Ok(None) | Err(_) => self.restore_elab(&saved),
            }
        }
        Ok(values)
    }

    fn synth_struct_parent(&mut self, parent: Name, ty: Expr, use_inhabited: bool) -> R<Option<Expr>> {
        if self.m.info().classes.contains_key(&parent)
            && let Some(inst) = self.m.synth_instance(ty)?
        {
            return Ok(Some(inst));
        }
        if !use_inhabited { return Ok(None); }
        let u = self.m.get_level(ty)?;
        let inhabited = self.mk_const_app("Inhabited", &[u], &[ty]);
        let Some(inst) = self.m.synth_instance(inhabited)? else { return Ok(None) };
        Ok(Some(self.mk_const_app("Inhabited.default", &[u], &[ty, inst])))
    }

    fn build_struct(
        &mut self,
        top: &Top,
        header: &CtorHeader,
        fields: &FxHashMap<Name, FieldVal>,
        values: &mut FxHashMap<Name, Expr>,
        omitted: &mut Vec<OmittedField>,
        lifted: &mut [Lifted],
    ) -> R<(Expr, Vec<u32>)> {
        let mut bound = Vec::new();
        let mut instance_fields = Vec::new();
        let mut ct = header.fields_ty;
        let mut args = Vec::new();
        while let E::Pi(fname, bi, raw, b) = self.m.st_ref().get(ct) {
            let raw = self.m.instantiate_beta_rev(raw, &args);
            let d = self.m.consume_type_annotations(raw);
            let v = if let Some(&value) = values.get(&fname) {
                let ty = self.m.infer(value)?;
                if !self.m.is_def_eq(raw, ty)? {
                    let name = self.m.st_ref().names.display(fname);
                    return err(format!("field `{name}` inferred from a parent class has type\n  {}\nbut is expected to have type\n  {}", self.show(ty), self.show(raw)));
                }
                value
            } else if let Some(field) = fields.get(&fname) {
                match field {
                    FieldVal::Term(stx) => {
                        let d = self.normalize_field_type(d, top)?;
                        let v = self.elab(stx, Some(d))?;
                        self.ensure_has_type(Some(d), v)?
                    }
                    FieldVal::Source(src) => {
                        let v = self.mk_projection(*src, fname)?;
                        self.ensure_has_type(Some(d), v)?
                    }
                    FieldVal::Proj(i) => {
                        let x = self.lifted_local(top, &mut lifted[*i], &mut bound, values)?;
                        let e = self.mk_projection(x, fname)?;
                        let et = self.m.infer(e)?;
                        if !self.m.is_def_eq(et, d)? {
                            let names = &self.m.st_ref().names;
                            return err(format!("type of field `{}` from structure `{}` does not match", names.display(fname), names.display(lifted[*i].parent)));
                        }
                        e
                    }
                }
            } else if top.use_defaults && bi == BI::Inst {
                let d = self.normalize_field_type(d, top)?;
                let mv = self.m.new_mvar(d, MKind::Synthetic);
                instance_fields.push(self.mvar_id(mv));
                mv
            } else if top.use_defaults && let Some(tac) = self.auto_param_tactic(raw) {
                // Lean's `processNoField`: an absent auto-param field is its tactic's block.
                let code = self.eval_syntax_constant(tac)?;
                let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), code]);
                let d = self.normalize_field_type(d, top)?;
                let by = by.with_source_info_recursive(top.stx.synth_info());
                let value = self.mk_tactic_mvar(&by, d, false);
                self.add_term_info(&by, value, None, None, super::info_tree::Elaborator::Anonymous, false);
                value
            } else {
                let ty = self.normalize_field_type(d, top)?;
                let mv = self.m.new_mvar(ty, MKind::Natural);
                omitted.push(OmittedField { name: fname, value: mv, ty: d, required: bi == BI::Default });
                mv
            };
            values.insert(fname, v);
            args.push(v);
            ct = b;
        }
        let value = self.m.st().beta(header.value, &args);
        for id in instance_fields {
            if !self.synth_inst_core(id)? {
                self.register(id, SynthKind::TypeClass);
            }
        }
        Ok((value, bound))
    }

    /// Supply each missing flat field from the first explicit source that has that field.
    fn add_source_fields(&mut self, target: Name, sources: &[Expr], fields: &mut Vec<Field>) -> R<()> {
        if sources.is_empty() { return Ok(()); }
        let mut missing: rustc_hash::FxHashSet<_> = self.flat_fields(target).into_iter().collect();
        for field in fields.iter() {
            missing.remove(&field.name);
        }
        for &src in sources {
            if missing.is_empty() { break; }
            let ty = self.m.infer(src)?;
            let ty = self.m.whnf(ty);
            let Some(s) = self.m.st_ref().head_const(ty) else { continue };
            for name in self.flat_fields(s) {
                if missing.remove(&name) {
                    fields.push(Field { name, val: FieldVal::Source(src) });
                }
            }
        }
        Ok(())
    }

    /// Lean's `getFnForFieldUsing?` for an ancestor's value or tactic default.
    pub(super) fn field_default_fn(&mut self, s: Name, f: Name, suffix: &str) -> Option<Name> {
        let proj = self.m.info().structures.get(&s).and_then(|si| si.field(f)).map(|fi| fi.proj_fn);
        let base = match proj {
            Some(p) => p,
            None => self.m.st().names.append(s, f),
        };
        let dfn = self.m.st().names.str(base, suffix);
        self.m.find(dfn).is_some().then_some(dfn)
    }


    /// Instantiate the structure parameters, then bind fields by name until the default's body.
    /// Structure declarations infer the universe arguments. An instance already has its constructor's levels.
    pub(super) fn instantiate_default_fn(&mut self, dfn: Name, levels: Option<&[Level]>, params: &[Expr], field: impl Fn(Name) -> Option<Expr>) -> R<Option<FieldDefault>> {
        let c = match levels {
            Some(us) => self.m.st().cnst(dfn, us),
            None => self.const_fresh(dfn),
        };
        let E::Const(_, us) = self.m.st_ref().get(c) else { unreachable!() };
        let Some(mut value) = self.m.instantiate_value(dfn, us) else { return Ok(None) };
        for &param in params {
            let E::Lam(_, _, domain, body) = self.m.st_ref().get(value) else { return Ok(None) };
            if levels.is_none() {
                let ty = self.m.infer(param)?;
                if !self.m.is_def_eq(ty, domain)? { return Ok(None); }
            }
            value = self.m.st().instantiate1(body, param);
        }
        let mut dependencies = Vec::new();
        while let E::Lam(name, _, domain, body) = self.m.st_ref().get(value) {
            let Some(arg) = field(name) else { return Ok(None) };
            let ty = self.m.infer(arg)?;
            if !self.m.is_def_eq(ty, domain)? { return Ok(None); }
            dependencies.push(name);
            value = self.m.st().instantiate1(body, arg);
        }
        let (head, args) = self.m.st_ref().app_args(value);
        if args.len() == 2 && self.m.st_ref().const_name(head) == Some(self.m.k().id) {
            value = args[1];
        }
        Ok(Some(FieldDefault { value, dependencies }))
    }

    fn field_mvar(&mut self, value: Expr) -> Option<u32> {
        let value = self.m.instantiate_mvars(value);
        match self.m.st_ref().get(value) {
            E::MVar(id) => Some(id),
            _ => None,
        }
    }

    /// Structure defaults are tried in rounds. A dependency leaves the pending set only after its
    /// assignment succeeded or it was already inferred. Failed assignments are retried after progress.
    fn resolve_defaults(&mut self, top: &Top, header: &CtorHeader, values: &FxHashMap<Name, Expr>, omitted: Vec<OmittedField>, use_inhabited: bool, ellipsis: bool) -> R<()> {
        if omitted.is_empty() { return Ok(()); }
        self.synthesize_with_defaults()?;
        let mut pending = Vec::new();
        for field in omitted {
            if !field.required && self.field_mvar(field.value).is_none() { continue; }
            let mut default = None;
            if top.use_defaults && let Some(dfn) = self.field_default_fn(top.name, field.name, "_default")
                .or_else(|| self.field_default_fn(top.name, field.name, "_inherited_default"))
            {
                default = self.instantiate_default_fn(dfn, Some(&header.levels), &header.params, |n| values.get(&n).copied())?;
                if default.is_none() {
                    let names = &self.m.st_ref().names;
                    self.errors.push(format!("default value for field `{}` of structure `{}` could not be instantiated, ignoring", names.display(field.name), names.display(top.name)));
                }
            }
            if default.is_none() && use_inhabited {
                let saved = self.m.save();
                match self.mk_default(field.ty) {
                    Ok(value) => default = Some(FieldDefault { value, dependencies: Vec::new() }),
                    Err(_) => self.m.restore(saved),
                }
            }
            pending.push(PendingField { field, default });
        }
        let mut unresolved: FxHashSet<_> = pending.iter().map(|p| p.field.name).collect();
        while !unresolved.is_empty() {
            let mut solved = Vec::new();
            let mut errors = Vec::new();
            for p in &mut pending {
                let Some(default) = &p.default else { continue };
                if default.dependencies.iter().any(|n| unresolved.contains(n)) { continue; }
                let field = &p.field;
                if let Some(id) = self.field_mvar(field.value) {
                    let ty = self.m.infer(default.value)?;
                    if !self.m.is_def_eq(field.ty, ty)? {
                        errors.push(format!("default value for field `{}` has type\n  {}\nbut is expected to have type\n  {}", self.m.st_ref().names.display(field.name), self.show(ty), self.show(field.ty)));
                        continue;
                    }
                    if !self.m.checked_assign(id, default.value)? {
                        errors.push(format!("Occurs check failed: Field `{}` of type\n  {}\ncannot be assigned the default value\n  {}", self.m.st_ref().names.display(field.name), self.show(field.ty), self.show(default.value)));
                        continue;
                    }
                } else if field.required {
                    p.default = None;
                }
                solved.push(field.name);
            }
            if solved.is_empty() {
                if ellipsis { return Ok(()); }
                return self.missing_struct_fields(&pending, errors);
            }
            for n in solved { unresolved.remove(&n); }
            pending.retain(|p| p.default.is_none() || unresolved.contains(&p.field.name));
        }
        Ok(())
    }

    fn missing_struct_fields(&mut self, pending: &[PendingField], mut reasons: Vec<String>) -> R<()> {
        let all_have_defaults = pending.iter().all(|p| p.default.is_some());
        let mut names = Vec::new();
        for p in pending {
            let field = &p.field;
            let name = self.m.st_ref().names.display(field.name);
            if p.default.is_none() || all_have_defaults { names.push(format!("`{name}`")); }
            let value = self.m.instantiate_mvars(field.value);
            if !matches!(self.m.st_ref().get(value), E::MVar(_)) {
                reasons.push(format!("Field `{name}` must be explicitly provided; its synthesized value is\n  {}", self.show(value)));
            }
        }
        let mut message = format!("Fields missing: {}", names.join(", "));
        for reason in reasons {
            message.push_str("\n\n");
            message.push_str(&reason);
        }
        err(message)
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

    /// Lean's `expandStructInstField`: ascribe the body, apply its visibility, then add the field binders.
    fn expand_struct_inst_field(&mut self, rest: &Syntax) -> R<Syntax> {
        let decl = rest.arg(2);
        let (private, mut val) = if decl.kind() == self.k.struct_inst_field_def {
            (decl.arg(1).nargs() > 0, decl.arg(2))
        } else if decl.kind() == self.k.struct_inst_field_eqns {
            (decl.arg(0).nargs() > 0, self.expand_match_alts_into_match(&decl.arg(1), false))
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
        if private {
            val = Syntax::node(self.k.private_decl, vec![Syntax::atom("private_decl%"), val]);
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
        let r = self.map_struct_expr(e, &mut |_, _| Ok(None), &mut |me, v| Ok(me.eta_struct(v, structs)?.unwrap_or(v)));
        self.m.set_lctx(saved);
        r
    }

    fn map_struct_expr(&mut self, e: Expr, pre: &mut impl FnMut(&mut Self, Expr) -> R<Option<Expr>>,
        post_app: &mut impl FnMut(&mut Self, Expr) -> R<Expr>) -> R<Expr> {
        if let Some(v) = pre(self, e)? { return Ok(v); }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let f2 = self.map_struct_expr(f, pre, post_app)?;
                let mut args2 = Vec::with_capacity(args.len());
                for &a in &args {
                    args2.push(self.map_struct_expr(a, pre, post_app)?);
                }
                let e2 = if f2 == f && args2 == args { e } else { self.m.st().apps(f2, &args2) };
                post_app(self, e2)
            }
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let pi = matches!(self.m.st_ref().get(e), E::Pi(..));
                let d = self.map_struct_expr(d, pre, post_app)?;
                let xv = self.m.push_local(x, d, None, bi, false);
                let b = self.m.st().instantiate1(b, xv);
                let b = self.map_struct_expr(b, pre, post_app)?;
                if pi { self.m.mk_forall(&[xv], b) } else { self.m.mk_lambda(&[xv], b) }
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.map_struct_expr(t, pre, post_app)?;
                let v = self.map_struct_expr(v, pre, post_app)?;
                let xv = self.m.push_local(x, t, Some(v), BI::Default, nd);
                let b = self.m.st().instantiate1(b, xv);
                let b = self.map_struct_expr(b, pre, post_app)?;
                let id = self.m.fvar_id(xv);
                let b = self.m.st().abstract_fvars(b, &[id]);
                Ok(self.m.st().mk(E::Let(x, t, v, b, nd)))
            }
            E::MData(kv, b) => {
                let b = self.map_struct_expr(b, pre, post_app)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.map_struct_expr(b, pre, post_app)?;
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
