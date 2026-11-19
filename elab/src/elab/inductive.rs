//! Lean's `inductive` and `structure` commands (`Lean.Elab.Inductive`, `Lean.Elab.Structure`, over
//! `Lean.Elab.MutualInductive`) for one inductive type: the header and the constructors elaborated under the
//! section variables, the parameters and the type as a local (`withInductiveLocalDecls`), the resulting universe
//! inferred (`inferResultingUniverse`), and the block's constants, the type's and its constructors', for the
//! kernel to declare. A structure's constructor is its fields'.
use super::decl::Var;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level, LevelStore};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// One type of an inductive block: its command's declaration syntax, constructors and name, and the name whose last
/// component names the type's local while it is elaborated (`shortDeclName`; a `coinductive` predicate's, for its
/// flat type).
pub(super) struct IndView<'a> {
    pub d: Syntax,
    pub ctors: Ctors<'a>,
    pub name: Name,
    pub short: Name,
}

/// Where a block's constructors come from.
#[derive(Clone, Copy)]
pub(super) enum Ctors<'a> {
    /// An `inductive` command's `ctor` nodes.
    Inductive(&'a Syntax),
    /// A `structure` command's constructor and fields (its optional `where` part), its `extends` clause, and
    /// whether it declares a class.
    Structure { block: &'a Syntax, parents: &'a Syntax, class: bool },
}

/// A structure a structure being elaborated extends through subobjects: at its universes and parameters, the local
/// standing for its value, and the locals of its fields in order.
struct Ancestor {
    s: Name,
    us: Vec<Level>,
    args: Vec<Expr>,
    local: Option<Expr>,
    fields: Vec<Expr>,
}

/// A direct parent and, when its fields share storage, its type and value abstracted over the constructor fields.
#[derive(Clone)]
pub(super) struct StructureParent {
    pub field: Name,
    pub structure: Name,
    pub copied: Option<[Expr; 2]>,
}

#[derive(Default)]
struct StructureFields {
    stored: Vec<Expr>,
    lets: Vec<(u32, Expr)>,
    names: Vec<Name>,
    ancestors: Vec<Ancestor>,
    parent_lets: Vec<u32>,
    inherited: usize,
}

impl<C: Core> Elab<C> {
    /// The constants of an `inductive` or `structure` command `d` declaring `name`: the type first, then its
    /// constructors in order.
    pub(super) fn elab_inductive(&mut self, d: &Syntax, ctors_stx: Ctors, name: Name, vars: &[Var]) -> R<Vec<Const>> {
        self.elab_inductives(&[IndView { d: d.clone(), ctors: ctors_stx, name, short: name }], vars, false)
    }

    /// Lean's `elabInductiveViews` for the block `views` (a `mutual` block's inductive types, or one `inductive` or
    /// `structure`): its types, then their constructors in order. The types share the first header's parameters
    /// (`checkHeaders`), each header's own parameters checked against them; the indices every constructor of the
    /// block keeps fixed become parameters, the resulting universe is inferred from all the constructors.
    pub(super) fn elab_inductives(&mut self, views: &[IndView], vars: &[Var], unsafe_: bool) -> R<Vec<Const>> {
        self.aux_rec_decls.clear();
        self.section_fvars.clear();
        // A structure's parts, which this block's structure (if any) sets: none left from a failed command.
        self.struct_subobjects.clear();
        self.struct_parents.clear();
        self.struct_defaults.clear();
        self.struct_inherited_defaults.clear();
        self.struct_auto_params.clear();
        self.struct_protected.clear();
        self.struct_param_overrides.clear();
        self.struct_private.clear();
        // The universe names: the scope's, those the section variables auto-bind, then the declaration's own
        // (`expandDeclId` inside `runTermElabM`), the same for every type.
        let decl_univs = |d: &Syntax| -> Vec<Name> {
            let us = d.arg(1).arg(1);
            if us.nargs() > 0 { us.arg(1).args().iter().filter_map(|u| u.ident_name()).collect() } else { Vec::new() }
        };
        let own = decl_univs(&views[0].d);
        if views.iter().any(|v| decl_univs(&v.d) != own) {
            return err("invalid mutual inductive declaration, all types must have the same universe parameters");
        }
        self.level_names = self.scope.univs.clone();
        // Section variables (Lean's `runTermElabM`), auto-bound implicits first.
        let (var_fvars, var_autos) = self.with_auto_bound(|me| {
            let mut xs = Vec::new();
            for v in vars {
                let t = me.elab_type(&v.ty)?;
                me.synthesize(Postpone::Yes)?;
                let n = v.local_name(me);
                xs.push(me.m.push_local(n, t, None, v.bi, false));
            }
            me.synthesize(Postpone::No)?;
            Ok(xs)
        })?;
        let var_fvars = self.add_auto_bound(var_autos, var_fvars, &mut [])?;
        self.add_decl_univs(&own)?;
        self.section_fvars = vars.iter().map(|v| v.uid).zip(var_fvars[var_fvars.len() - vars.len()..].iter().copied()).collect();
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        // The headers (`elabHeadersAux`): the binders are the parameters, with the auto-bound implicits they
        // introduce; those the type introduces are indices. The type is `Sort _` when omitted. The first header's
        // parameters stay in the context; another header's must agree with them (`checkParamsAndResultType`).
        let mut params: Vec<Expr> = Vec::new();
        let mut tys: Vec<Expr> = Vec::new();
        for (i, v) in views.iter().enumerate() {
            let sig = v.d.arg(2);
            let binders: Vec<Syntax> = sig.arg(0).args().to_vec();
            let ty_spec = sig.arg(1);
            let ty_stx = if ty_spec.kind() == self.k.type_spec {
                Some(ty_spec.arg(1))
            } else if ty_spec.nargs() > 0 {
                Some(ty_spec.arg(0).arg(1))
            } else {
                None
            };
            let lctx = self.m.lctx();
            let ((ps, ty), autos) = self.with_auto_bound(|me| {
                let ps = me.elab_binders(&binders)?;
                let ty = match &ty_stx {
                    Some(t) => {
                        let lctx = me.m.lctx();
                        let (t, indices) = me.with_auto_bound(|me| {
                            let t = me.elab_type(t)?;
                            me.synthesize(Postpone::No)?;
                            Ok(t)
                        })?;
                        let mut t = t;
                        let indices = me.add_auto_bound(indices, Vec::new(), std::slice::from_mut(&mut t))?;
                        let t = me.m.instantiate_mvars(t);
                        let t = me.m.mk_forall(&indices, t)?;
                        me.m.set_lctx(lctx);
                        t
                    }
                    None => {
                        let u = me.m.new_lmvar();
                        me.m.st().sort(u)
                    }
                };
                Ok((ps, ty))
            })?;
            let mut ty = ty;
            let ps = self.add_auto_bound(autos, ps, std::slice::from_mut(&mut ty))?;
            let ty = self.m.instantiate_mvars(ty);
            if i == 0 {
                params = ps;
                tys.push(ty);
                continue;
            }
            // `checkHeaders`: the same number of parameters, of the first header's types; the type over the first
            // header's parameters.
            if ps.len() != params.len() {
                return err("invalid inductive type, number of parameters mismatch in mutually inductive datatypes");
            }
            let mut t = self.m.mk_forall(&ps, ty)?;
            self.m.set_lctx(lctx);
            for &p in &params {
                let E::Pi(_, _, dom, b) = self.m.st_ref().get(t) else { unreachable!("a header binds its parameters") };
                let pt = self.m.fdecl(self.m.fvar_id(p)).ty;
                if !self.m.is_def_eq(dom, pt)? {
                    return err("invalid mutually inductive types, parameter types mismatch");
                }
                t = self.m.st().instantiate1(b, p);
            }
            tys.push(t);
        }
        // Lean's `allUserLevelNames`: the universe names once the headers are elaborated, their auto-bound ones
        // included.
        let user_univs = self.level_names.clone();
        let mut nindices_of = Vec::new();
        let mut headers = Vec::new();
        for &ty in &tys {
            let (n, result) = {
                let (mut n, mut t) = (0u32, ty);
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                    n += 1;
                    t = b;
                }
                (n, t)
            };
            let E::Sort(_) = self.m.st_ref().get(result) else {
                return err("invalid inductive type, resultant type is not a sort");
            };
            nindices_of.push(n);
            headers.push(self.m.mk_forall(&params, ty)?);
        }
        // The types as auxiliary declarations under their short names (`withInductiveLocalDecls`), their types over
        // the parameters.
        let mut inds = Vec::new();
        for (v, &header) in views.iter().zip(&headers) {
            let (base, scopes) = self.split_macro_scopes(v.short);
            let part = self.m.st_ref().names.part(base);
            let short = self.m.st().names.mk(Name::ANON, part);
            let short = self.review(short, scopes);
            let ind = self.m.push_local(short, header, None, BI::Default, false);
            self.aux_rec_decls.push((self.m.fvar_id(ind), v.name));
            inds.push(ind);
        }
        let ind_ids: Vec<u32> = inds.iter().map(|&x| self.m.fvar_id(x)).collect();
        // The constructors (`elabCtors`): binders and type under the parameters, the type `I params` when omitted;
        // each is `∀ params, binders → type`.
        let mut ctors_of: Vec<Vec<(Name, Expr)>> = Vec::new();
        let mut struct_param_fvars: Vec<(Name, Vec<(u32, BI)>)> = Vec::new();
        for (vi, v) in views.iter().enumerate() {
            let (name, ind, nindices) = (v.name, inds[vi], nindices_of[vi]);
            let ind_id = ind_ids[vi];
            let ind_params = self.m.st().apps(ind, &params);
            let mut ctors: Vec<(Name, Expr)> = Vec::new();
            let cs = match v.ctors {
                Ctors::Inductive(cs) => cs.args().to_vec(),
                Ctors::Structure { block, parents, class } => {
                    if views.len() > 1 {
                        return err("mutual: structures are not supported yet");
                    }
                    ctors.push(self.structure_ctor(&params, block, parents, class, name, ind_params, &mut struct_param_fvars)?);
                    Vec::new()
                }
            };
            for c in cs {
                let cmods = c.arg(2);
                if cmods.arg(5).nargs() > 0 {
                    return err("Invalid modifier: Constructors cannot be marked as `unsafe`");
                }
                if cmods.has_atom("private") {
                    return err("private constructors are not supported yet");
                }
                let id = c.arg(3).ident_name().unwrap_or(Name::ANON);
                let cname = self.m.st().names.append_scoped(name, id);
                if cmods.has_atom("protected") {
                    if self.m.st_ref().names.is_private(name) {
                        return err("Constructor cannot be `protected` because it is already in a `private` inductive datatype");
                    }
                    self.new_entries.push(crate::record::Record::Tag(crate::record::Tag::Protected, cname));
                }
                let csig = c.arg(4);
                let cbinders: Vec<Syntax> = csig.arg(0).args().to_vec();
                let cspec = csig.arg(1);
                let cty_stx = if cspec.kind() == self.k.type_spec {
                    Some(cspec.arg(1))
                } else if cspec.nargs() > 0 {
                    Some(cspec.arg(0).arg(1))
                } else {
                    None
                };
                let lctx = self.m.lctx();
                let ((xs, t), cautos) = self.with_auto_bound(|me| {
                    let xs = me.elab_binders(&cbinders)?;
                    let t = match &cty_stx {
                        Some(t) => {
                            let t = me.elab_type(t)?;
                            me.synthesize(Postpone::Yes)?;
                            t
                        }
                        None if nindices > 0 => {
                            return err(format!(
                                "Missing resulting type for constructor `{}`: Its resulting type must be specified because it is part of an inductive family declaration",
                                me.m.st_ref().names.display(cname)
                            ));
                        }
                        None => ind_params,
                    };
                    let mut t = me.m.instantiate_mvars(t);
                    if cty_stx.is_some() {
                        for &other in &inds {
                            t = me.check_param_occs(t, other, &params)?;
                        }
                    }
                    me.synthesize(Postpone::No)?;
                    Ok((xs, t))
                })?;
                let mut t = t;
                let xs = self.add_auto_bound(cautos, xs, std::slice::from_mut(&mut t))?;
                // `extraCtorParams`: the type's unassigned metavariables become the first fields.
                let t0 = t;
                let xs = self.bind_unassigned_before(t0, xs, std::slice::from_mut(&mut t));
                let t = self.m.instantiate_mvars(t);
                let mut r = t;
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(r) {
                    r = b;
                }
                let (head, _) = self.m.st().app_args(r);
                if !matches!(self.m.st_ref().get(head), E::FVar(f) if f == ind_id) {
                    return err(format!("unexpected constructor resulting type for '{}'", self.m.st_ref().names.display(cname)));
                }
                let cty = self.m.mk_forall(&xs, t)?;
                let cty = self.reorder_ctor_args(cty, ind)?;
                self.m.set_lctx(lctx);
                ctors.push((cname, cty));
            }
            ctors_of.push(ctors);
        }
        self.synthesize(Postpone::No)?;
        for h in headers.iter_mut() {
            *h = self.m.instantiate_mvars(*h);
        }
        for cs in ctors_of.iter_mut() {
            for c in cs.iter_mut() {
                c.1 = self.m.instantiate_mvars(c.1);
            }
        }
        // `fixedIndicesToParams`: the prefix of the indices every constructor keeps fixed become parameters, the
        // same for every type of the block.
        let mut promoted = usize::MAX;
        for vi in 0..views.len() {
            promoted = promoted.min(self.fixed_indices_to_params(tys[vi], inds[vi], &ctors_of[vi])?);
        }
        let all_ctors: Vec<(Name, Expr)> = ctors_of.iter().flatten().cloned().collect();
        let mut result_assignments = Vec::new();
        for vi in 0..views.len() {
            let (level, assignment) = self.infer_resulting_universe(tys[vi], headers[vi], ind_ids[vi], &all_ctors, promoted)?;
            self.propagate_universes_to_ctors(level, &ctors_of[vi], promoted)?;
            if let Some(assignment) = assignment {
                result_assignments.push(assignment);
            }
        }
        // Normalize the inferred result after its metavariables have their final parameter names.
        if !result_assignments.is_empty() {
            let mut variables = Vec::new();
            let mut seen = rustc_hash::FxHashSet::default();
            for &header in &headers {
                let h = self.m.instantiate_mvars(header);
                self.collect_level_mvars(h, &mut variables, &mut seen);
            }
            for &(_, inferred) in &result_assignments {
                let l = self.m.instantiate_level(inferred);
                self.level_mvars_of(l, &mut variables);
            }
            for m in variables {
                if self.m.is_lassignable(m) && !result_assignments.iter().any(|&(r, _)| r == m) {
                    let param = self.fresh_level_param();
                    self.m.lassign_set(m, param);
                }
            }
            for (m, inferred) in result_assignments {
                let l = self.m.instantiate_level(inferred);
                let l = self.m.normalize_level(l);
                self.m.lassign_set(m, l);
            }
        }
        let mut headers: Vec<Expr> = headers.iter().map(|&h| {
            let h = self.m.instantiate_mvars(h);
            self.level_mvar_to_param(h, true)
        }).collect();
        let mut ctor_tys_of: Vec<Vec<Expr>> = Vec::new();
        for cs in &ctors_of {
            let mut tys = Vec::new();
            for (_, t) in cs {
                let t = self.m.instantiate_mvars(*t);
                tys.push(self.level_mvar_to_param(t, false));
            }
            ctor_tys_of.push(tys);
        }
        for (vi, v) in views.iter().enumerate() {
            for &e in std::iter::once(&headers[vi]).chain(&ctor_tys_of[vi]) {
                if self.m.st_ref().ex.has_any_mvar(e) {
                    return err(format!("failed to infer universe levels in '{}'", self.m.st_ref().names.display(v.name)));
                }
            }
        }
        // The section variables the block uses (`withUsed`), before the parameters.
        let mut es = headers.clone();
        es.extend(ctor_tys_of.iter().flatten());
        let mut struct_parents = std::mem::take(&mut self.struct_parents);
        for parent in &mut struct_parents {
            if let Some(terms) = &mut parent.copied {
                for term in terms {
                    let t = self.m.instantiate_mvars(*term);
                    *term = self.level_mvar_to_param(t, false);
                    es.push(*term);
                }
            }
        }
        let used = self.used_vars(&var_ids, &es);
        let used: Vec<u32> = var_ids.iter().copied().filter(|x| used.contains(x)).collect();
        // `updateParams`: section variable domains can introduce levels absent from the open headers.
        for (v, header) in views.iter().zip(&mut headers) {
            let ty = self.m.mk_binding(false, &used, *header, false)?;
            *header = self.closed_type(ty, v.name)?;
        }
        es[..headers.len()].copy_from_slice(&headers);
        let lparams = self.sort_level_params(&user_univs, &es);
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        // `replaceIndFVarsWithConsts`: each type's local becomes its constant applied to the section variables.
        let used_fvars: Vec<Expr> = used.iter().map(|&x| self.m.st().fvar(x)).collect();
        let ks: Vec<Expr> = views.iter().map(|v| {
            let k = self.m.st().cnst(v.name, &us);
            self.m.st().apps(k, &used_fvars)
        }).collect();
        let nparams = (used.len() + params.len() + promoted) as u32;
        let param_ids: Vec<u32> = params.iter().map(|&x| self.m.fvar_id(x)).collect();
        let all: Vec<Name> = views.iter().map(|v| v.name).collect();
        let mut out = Vec::new();
        for (vi, v) in views.iter().enumerate() {
            out.push(Const {
                name: v.name,
                lparams: lparams.clone(),
                ty: headers[vi],
                kind: Kind::Induct {
                    nparams,
                    nindices: nindices_of[vi] - promoted as u32,
                    all: all.clone(),
                    ctors: ctors_of[vi].iter().map(|c| c.0).collect(),
                    is_rec: false,
                    reflexive: false,
                    nnested: 0,
                },
                unsafe_,
            });
        }
        let replace_inds = |me: &mut Self, e: Expr| -> Expr {
            let ab = me.m.st().abstract_fvars(e, &ind_ids);
            me.m.st().instantiate_rev(ab, &ks)
        };
        for parent in &mut struct_parents {
            if let Some(terms) = &mut parent.copied {
                for term in terms {
                    let t = replace_inds(self, *term);
                    let t = self.m.mk_binding(true, &param_ids, t, false)?;
                    let t = self.m.mk_binding(true, &used, t, false)?;
                    *term = self.closed_type(t, parent.field)?;
                }
            }
        }
        self.struct_parents = struct_parents;
        // `addDefaults`: the parameters implicit, the type's local its constant.
        let name = views[0].name;
        let mut closed = Vec::new();
        for (field, v) in std::mem::take(&mut self.struct_defaults) {
            let v = self.m.instantiate_mvars(v);
            let v = replace_inds(self, v);
            let v = self.m.mk_binding(true, &param_ids, v, false)?;
            let v = self.m.mk_binding(true, &used, v, false)?;
            let v = self.lambda_implicit(v, used.len() + param_ids.len());
            let v = self.closed_type(v, name)?;
            closed.push((field, v));
        }
        self.struct_defaults = closed;
        let mut closed = Vec::new();
        for (field, from, v) in std::mem::take(&mut self.struct_inherited_defaults) {
            let v = self.m.instantiate_mvars(v);
            let v = replace_inds(self, v);
            let v = self.m.mk_binding(true, &param_ids, v, false)?;
            let v = self.m.mk_binding(true, &used, v, false)?;
            let v = self.lambda_implicit(v, used.len() + param_ids.len());
            let v = self.closed_type(v, name)?;
            closed.push((field, from, v));
        }
        self.struct_inherited_defaults = closed;
        if !struct_param_fvars.is_empty() {
            let mut all_params: Vec<u32> = used.clone();
            all_params.extend(&param_ids);
            for (field, ovs) in struct_param_fvars {
                let mapped: Vec<(usize, BI)> = ovs
                    .into_iter()
                    .filter_map(|(fid, bi)| all_params.iter().position(|&p| p == fid).map(|idx| (idx, bi)))
                    .collect();
                if !mapped.is_empty() {
                    self.struct_param_overrides.push((field, mapped));
                }
            }
        }
        for (vi, v) in views.iter().enumerate() {
            for (cidx, ((cname, _), &t)) in ctors_of[vi].iter().zip(&ctor_tys_of[vi]).enumerate() {
                let t = replace_inds(self, t);
                // `withExplicitToImplicit`: the section variables and the parameters are implicit in constructors.
                let mut all_bound: Vec<u32> = used.clone();
                all_bound.extend(&param_ids);
                let t = self.m.mk_binding(false, &param_ids, t, false)?;
                let t = self.m.mk_binding(false, &used, t, false)?;
                let t = self.explicit_to_implicit(t, all_bound.len());
                let t = self.closed_type(t, *cname)?;
                let mut nfields = 0;
                let mut r = t;
                for _ in 0..nparams {
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(r) else { unreachable!("a constructor binds the parameters") };
                    r = b;
                }
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(r) {
                    nfields += 1;
                    r = b;
                }
                out.push(Const {
                    name: *cname,
                    lparams: lparams.clone(),
                    ty: t,
                    kind: Kind::Ctor { induct: v.name, cidx: cidx as u32, nparams, nfields },
                    unsafe_,
                });
            }
        }
        Ok(out)
    }

    /// Lean's `typelessBinder?` + `elabParamInfoUpdates` (`MutualInductive.lean:430-468`):
    /// peels leading typeless bracketed binders that name header parameters (and not previously declared fields),
    /// returning the remaining binders and `(param_fvar_id, new_bi)` overrides.
    fn elab_param_info_updates(
        &mut self,
        struct_params: &[Expr],
        binders: &[Syntax],
        field_ids: &[u32],
    ) -> R<(Vec<Syntax>, Vec<(u32, BI)>)> {
        let param_ids: Vec<u32> = struct_params.iter().map(|&p| self.m.fvar_id(p)).collect();
        let lctx = self.m.lctx();
        let mut overrides = Vec::new();
        for (i, b) in binders.iter().enumerate() {
            let k = b.kind();
            let parsed: Option<(Vec<Name>, BI)> = if k == self.k.explicit_binder {
                if b.arg(2).nargs() == 0 && b.arg(3).nargs() == 0 {
                    let ids: Option<Vec<Name>> = b.arg(1).args().iter().map(|a| a.ident_name()).collect();
                    ids.map(|v| (v, BI::Default))
                } else {
                    None
                }
            } else if k == self.k.implicit_binder {
                if b.arg(2).nargs() == 0 {
                    let ids: Option<Vec<Name>> = b.arg(1).args().iter().map(|a| a.ident_name()).collect();
                    ids.map(|v| (v, BI::Implicit))
                } else {
                    None
                }
            } else if k == self.k.strict_implicit_binder {
                if b.arg(2).nargs() == 0 {
                    let ids: Option<Vec<Name>> = b.arg(1).args().iter().map(|a| a.ident_name()).collect();
                    ids.map(|v| (v, BI::StrictImplicit))
                } else {
                    None
                }
            } else if k == self.k.inst_binder {
                if b.arg(1).nargs() == 0 {
                    b.arg(2).ident_name().map(|id| (vec![id], BI::Inst))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((ids, bi)) = parsed else {
                return Ok((binders[i..].to_vec(), overrides));
            };
            let mut decls = Vec::with_capacity(ids.len());
            for id in &ids {
                if let Some(fid) = self.m.ctx_find_name(lctx, *id)
                    && !field_ids.contains(&fid)
                {
                    decls.push(fid);
                }
            }
            if decls.len() != ids.len() {
                return Ok((binders[i..].to_vec(), overrides));
            }
            for fid in decls {
                if !param_ids.contains(&fid) {
                    return err("Only parameters appearing in the declaration header may have their binders kinds be overridden");
                }
                if let Some(existing) = overrides.iter_mut().find(|(p, _)| *p == fid) {
                    existing.1 = bi;
                } else {
                    overrides.push((fid, bi));
                }
            }
        }
        Ok((Vec::new(), overrides))
    }

    /// A structure's constructor (`mkCtor`): named by `block`'s `structCtor`, `mk` otherwise, and binding its
    /// parents' subobject fields (`withParents`) and then its own fields in order, each with its binder's kind and
    /// its binders' type, before `result`.
    #[allow(clippy::too_many_arguments)]
    fn structure_ctor(
        &mut self,
        struct_params: &[Expr],
        block: &Syntax,
        parents: &Syntax,
        class: bool,
        name: Name,
        result: Expr,
        param_overrides: &mut Vec<(Name, Vec<(u32, BI)>)>,
    ) -> R<(Name, Expr)> {
        let opt = if block.nargs() > 0 { block.arg(1) } else { Syntax::missing() };
        let fields: Vec<Syntax> = if block.nargs() > 0 { block.arg(2).arg(0).args().to_vec() } else { Vec::new() };
        let force_private = self.module_file && fields.iter().any(|f| f.arg(0).arg(2).has_atom("private"));
        let (id, private) = if opt.nargs() > 0 {
            let ctor = opt.arg(0);
            let mods = ctor.arg(0);
            if mods.args().iter().enumerate().any(|(i, m)| i != 0 && i != 2 && m.nargs() > 0)
                || ctor.arg(2).nargs() > 0
            {
                return err("structure constructor modifiers not supported yet");
            }
            let private = mods.arg(2).has_atom("private");
            if !private && force_private {
                return err("Constructor must be `private` because one or more of this structure's fields are `private`");
            }
            (ctor.arg(1).ident_name().unwrap_or(Name::ANON), private)
        } else {
            (self.m.n("mk"), force_private)
        };
        let cname = self.m.st().names.append_scoped(name, id);
        let cname = if private { self.mk_private_name(cname) } else { cname };
        let lctx = self.m.lctx();
        // Fields reached through their parents' projections are local lets. The constructor stores
        // subobjects when possible, and fields that belong to a copied parent individually.
        let mut members = StructureFields::default();
        let mut parents_with_locals = Vec::new();
        let mut defaults: Vec<(u32, Name, usize, Syntax)> = Vec::new();
        let mut auto_params: Vec<(usize, Name, Level)> = Vec::new();
        if parents.nargs() > 0 {
            for p in parents.arg(0).arg(1).args().iter().filter(|p| p.atom_val().is_none()) {
                parents_with_locals.push(self.structure_parent(p, class, &mut members)?);
            }
        }
        members.inherited = members.names.len();
        for f in fields {
            let k = self.m.st_ref().names.display(f.kind());
            let (bi, ids, sig, default) = match k.as_str() {
                "Lean.Parser.Command.structExplicitBinder" => (BI::Default, f.arg(2).args().to_vec(), f.arg(3), f.arg(4)),
                "Lean.Parser.Command.structImplicitBinder" => (BI::Implicit, f.arg(2).args().to_vec(), f.arg(3), Syntax::missing()),
                "Lean.Parser.Command.structInstBinder" => (BI::Inst, f.arg(2).args().to_vec(), f.arg(3), Syntax::missing()),
                "Lean.Parser.Command.structSimpleBinder" => (BI::Default, vec![f.arg(1)], f.arg(2), f.arg(3)),
                _ => return err(format!("structure field not supported: {k}")),
            };
            let mods = f.arg(0);
            if mods.args().iter().enumerate().any(|(i, m)| !matches!(i, 0 | 2 | 3) && m.nargs() > 0) {
                return err("structure field modifiers not supported yet");
            }
            let protected = mods.arg(3).has_atom("protected");
            let private = mods.arg(2).has_atom("private");
            // `binderDefault` (` := v`) or `binderTactic` (` := by tac`).
            let (default, tactic) = if default.nargs() == 0 {
                (None, None)
            } else if default.arg(0).kind() == self.k.binder_tactic {
                (None, Some(default.arg(0).arg(2)))
            } else {
                (Some(default.arg(0).arg(1)), None)
            };
            let raw_binders: Vec<Syntax> = sig.arg(0).args().to_vec();
            let ty_spec = sig.arg(1);
            // No type: a fresh type metavariable, which the default value's elaboration assigns.
            let ty_stx = if ty_spec.kind() == self.k.type_spec {
                Some(ty_spec.arg(1))
            } else if ty_spec.nargs() > 0 {
                Some(ty_spec.arg(0).arg(1))
            } else {
                None
            };
            for id in ids {
                let n = id.ident_name().unwrap_or(Name::ANON);
                let n = self.m.st().names.erase_macro_scopes(n);
                if let Some(inherited) = self.structure_field_local(&members, n) {
                    let id = self.m.fvar_id(inherited);
                    let is_parent = members.parent_lets.contains(&id) || self.struct_subobjects.iter().any(|&(p, _)| p == n);
                    let was_inherited = members.names[..members.inherited].contains(&n);
                    if !was_inherited || is_parent {
                        return err(format!("field '{}' has already been declared in a parent structure", self.m.st_ref().names.display(n)));
                    }
                    if let Some(value) = default.as_ref() {
                        if defaults.iter().any(|&(x, _, _, _)| x == id) {
                            return err(format!("field '{}' already has a default value", self.m.st_ref().names.display(n)));
                        }
                        let mut val = value.clone();
                        if let Some(ty) = &ty_stx {
                            let null = Syntax::node(self.k.null, vec![ty.clone()]);
                            val = Syntax::node(self.k.type_ascription, vec![Syntax::atom("("), val, Syntax::atom(":"), null, Syntax::atom(")")]);
                        }
                        if !raw_binders.is_empty() {
                            let bs = Syntax::node(self.k.null, raw_binders.clone());
                            let ret = Syntax::node(self.k.null, vec![]);
                            let basic = Syntax::node(self.k.basic_fun, vec![bs, ret, Syntax::atom("=>"), val]);
                            val = Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), basic]);
                        }
                        defaults.push((id, n, 0, val));
                        continue;
                    }
                    if let Some(tac) = &tactic
                        && raw_binders.is_empty()
                        && ty_stx.is_none()
                    {
                        let proj = self.m.st().names.append(name, n);
                        let c = self.m.st().names.str(proj, "_autoParam");
                        self.declare_tactic_syntax(tac, c, crate::modules::Exported::AsIs)?;
                        self.struct_auto_params.push((n, c));
                        continue;
                    }
                    return err(format!("field '{}' has already been declared in a parent structure", self.m.st_ref().names.display(n)));
                }
                let mut field_ids: Vec<u32> = members.stored.iter().map(|&x| self.m.fvar_id(x)).collect();
                field_ids.extend(members.lets.iter().map(|&(id, _)| id));
                let (binders, overrides) = self.elab_param_info_updates(struct_params, &raw_binders, &field_ids)?;
                if !overrides.is_empty() {
                    param_overrides.push((n, overrides));
                }
                // Lean's `elabFieldType`: the field's binders around its type.
                let flctx = self.m.lctx();
                let ((t, nys), autos) = self.with_auto_bound(|me| {
                    let ys = me.elab_binders(&binders)?;
                    let t = match &ty_stx {
                        Some(t) => me.elab_type(t)?,
                        None => me.m.new_type_mvar(),
                    };
                    // `synthesizeSyntheticMVarsNoPostponing`, default instances included, before the auto-bound
                    // implicits are added.
                    me.synthesize(Postpone::No)?;
                    let t = me.m.instantiate_mvars(t);
                    Ok((me.m.mk_forall(&ys, t)?, ys.len()))
                })?;
                let mut t = t;
                let autos = self.add_auto_bound(autos, Vec::new(), std::slice::from_mut(&mut t))?;
                let nbinders = autos.len() + nys;
                let t = self.m.mk_forall(&autos, t)?;
                self.m.set_lctx(flctx);
                members.names.push(n);
                if private {
                    self.struct_private.push(n);
                }
                if protected {
                    self.struct_protected.push(n);
                }
                let t = self.zeta_lets(t, &members.lets);
                let x = self.m.push_local(n, t, None, bi, false);
                if let Some(v) = &default {
                    defaults.push((self.m.fvar_id(x), n, nbinders, v.clone()));
                }
                // `elabStructFieldDefaults`' auto-param: the tactic's syntax declared as `S.x._autoParam`, the
                // constructor's field `autoParam T S.x._autoParam` (`mkCtor`).
                if let Some(tac) = &tactic {
                    let proj = self.m.st().names.append(name, n);
                    let c = self.m.st().names.str(proj, "_autoParam");
                    self.declare_tactic_syntax(tac, c, crate::modules::Exported::AsIs)?;
                    let u = self.m.get_level(t)?;
                    auto_params.push((members.stored.len(), c, u));
                    self.struct_auto_params.push((n, c));
                }
                members.stored.push(x);
            }
        }
        self.struct_defaults = self.elab_field_defaults(&defaults, &members)?;
        self.struct_inherited_defaults = self.inherited_field_defaults(&members)?;
        for (field, structure, local) in parents_with_locals {
            let copied = if members.stored.contains(&local) {
                None
            } else {
                let decl = self.m.fdecl(self.m.fvar_id(local)).clone();
                let ty = self.zeta_lets(decl.ty, &members.lets);
                let value = self.zeta_lets(local, &members.lets);
                Some([self.m.mk_lambda(&members.stored, ty)?, self.m.mk_lambda(&members.stored, value)?])
            };
            self.struct_parents.push(StructureParent { field, structure, copied });
        }
        let t = self.m.mk_forall(&members.stored, result)?;
        let mut t = self.wrap_auto_params(t, 0, &auto_params);
        if !members.ancestors.is_empty() {
            // `mkCtor` puts the entire constructor type in field normal form once every parent is known.
            let ancestors: Vec<_> = members.ancestors.iter().map(|p| p.s).collect();
            t = self.reduce_field_projs(t, &ancestors);
            t = self.eta_struct_reduce(t, &ancestors)?;
        }
        self.m.set_lctx(lctx);
        Ok((cname, t))
    }

    /// `t` with the domain of its `i`-th binder `autoParam.{u} d c` for each `(i, c, u)`.
    fn wrap_auto_params(&mut self, t: Expr, i: usize, auto_params: &[(usize, Name, Level)]) -> Expr {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.wrap_auto_params(b, i + 1, auto_params);
        let d = match auto_params.iter().find(|(j, _, _)| *j == i) {
            Some(&(_, c, u)) => {
                let tac = self.m.st().cnst(c, &[]);
                let ap = self.cnst_named("autoParam", &[u]);
                self.m.st().apps(ap, &[d, tac])
            }
            None => d,
        };
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `elabStructFieldDefaults` and `addDefaults`' abstraction over the fields: each default value
    /// elaborated against its field's type under the field's binders, with every field in scope but the field and
    /// those depending on it, then `id v` (the marker) under a binder for each field it mentions, in field order;
    /// the parameters stay free.
    fn elab_field_defaults(
        &mut self,
        defaults: &[(u32, Name, usize, Syntax)],
        members: &StructureFields,
    ) -> R<Vec<(Name, Expr)>> {
        let mut values = Vec::new();
        for (x, n, nbinders, stx) in defaults {
            let saved = self.m.lctx();
            let deps = self.collect_forward_deps(&[*x], false);
            let c = self.m.ctx_erase(saved, &deps);
            self.m.set_lctx(c);
            let r = (|| {
                let mut ty = self.m.fdecl(*x).ty;
                let mut ys = Vec::new();
                for _ in 0..*nbinders {
                    let E::Pi(y, bi, d, b) = self.m.st_ref().get(ty) else { unreachable!("a field's type binds its binders") };
                    let d = self.m.st().instantiate_rev(d, &ys);
                    ys.push(self.m.push_local(y, d, None, bi, false));
                    ty = b;
                }
                let ty = self.m.st().instantiate_rev(ty, &ys);
                let v = self.elab_ensuring(stx, Some(ty))?;
                self.synthesize(Postpone::No)?;
                let v = self.m.mk_lambda(&ys, v)?;
                Ok(self.m.instantiate_mvars(v))
            })();
            self.m.set_lctx(saved);
            values.push((*n, r?));
        }
        let (_, fields, _) = self.default_fn_fields(members);
        let typed: Vec<(Expr, Expr)> = fields.iter().map(|&x| {
            let t = self.m.fdecl(self.m.fvar_id(x)).ty;
            (x, self.parents_as_ctors(t, &members.ancestors))
        }).collect();
        let mut out = Vec::new();
        for (n, v) in values {
            let v = self.parents_as_ctors(v, &members.ancestors);
            out.push((n, self.default_fn_body(v, &typed)?));
        }
        Ok(out)
    }

    /// The locals a default can refer to, the ordinary fields it can bind, and the inherited ordinary fields.
    /// Follow their declaration order even when their constructor fields and projections use different storage.
    fn default_fn_fields(&mut self, members: &StructureFields) -> (Vec<(Name, Expr)>, Vec<Expr>, Vec<Expr>) {
        let mut locals = Vec::new();
        let mut fields = Vec::new();
        let mut inherited = Vec::new();
        for (i, &name) in members.names.iter().enumerate() {
            let x = self.structure_field_local(members, name).expect("a structure field local");
            locals.push((name, x));
            if members.parent_lets.contains(&self.m.fvar_id(x)) || self.struct_subobjects.iter().any(|&(f, _)| f == name) {
                continue;
            }
            fields.push(x);
            if i < members.inherited { inherited.push(x); }
        }
        (locals, fields, inherited)
    }

    fn structure_field_local(&mut self, members: &StructureFields, name: Name) -> Option<Expr> {
        members.stored.iter().copied().find(|&x| self.m.fdecl(self.m.fvar_id(x)).name == name)
            .or_else(|| {
                let &(id, _) = members.lets.iter().find(|&&(id, _)| self.m.fdecl(id).name == name)?;
                Some(self.m.st().fvar(id))
            })
    }

    /// `addDefault`'s value: `id v` (the marker) under a binder for each of the `fields` it mentions, in order, of
    /// the field's given type.
    fn default_fn_body(&mut self, v: Expr, fields: &[(Expr, Expr)]) -> R<Expr> {
        let t = self.m.infer(v)?;
        let u = self.m.get_level(t)?;
        let id = self.cnst_named("id", &[u]);
        let mut v = self.m.st().apps(id, &[t, v]);
        for &(f, ty) in fields.iter().rev() {
            let fid = self.m.fvar_id(f);
            let body = self.m.st().abstract_fvars(v, &[fid]);
            if self.m.st_ref().has_loose_bvar(body, 0) {
                let n = self.m.fdecl(fid).name;
                v = self.m.st().lam(n, BI::Default, ty, body);
            }
        }
        Ok(v)
    }

    /// `zetaDeltaFVars` of the parents and `fieldNormalizeExpr`: each subobject local the constructor of its
    /// fields' locals, then the ancestors' projections of constructors reduced.
    fn parents_as_ctors(&mut self, e: Expr, ancestors: &[Ancestor]) -> Expr {
        let mut e = self.m.instantiate_mvars(e);
        let mut constructors = rustc_hash::FxHashMap::default();
        for ancestor in ancestors {
            let Some(local) = ancestor.local else { continue };
            let Some((ctor, _, _)) = self.m.is_structure_like(ancestor.s) else { continue };
            let id = self.m.fvar_id(local);
            let c = self.m.st().cnst(ctor, &ancestor.us);
            let c = self.m.st().apps(c, &ancestor.args);
            let value = self.m.st().apps(c, &ancestor.fields);
            constructors.insert(id, value);
        }
        // A copied parent's constructor can refer to the locals of parents that came before it.
        // One pass replaces one edge of a parent dependency chain.
        for _ in 0..constructors.len() {
            let next = self.m.st().replace(e, &mut |st, term, _| match st.get(term) {
                E::FVar(id) => constructors.get(&id).copied(),
                _ if !st.has_fvar(term) => Some(term),
                _ => None,
            });
            if next == e {
                break;
            }
            e = next;
        }
        let names: Vec<Name> = ancestors.iter().map(|a| a.s).collect();
        self.reduce_field_projs(e, &names)
    }

    /// The defaults the parents' fields inherit (`getFieldDefault?` as `withStructFields` collects them): for each
    /// field from a parent, each ancestor's default value for it (`getDefaultFnForField?`) instantiated at the
    /// ancestor's parameters and the fields by name (`instantiateStructDefaultValueFn?`), over the fields as
    /// `addDefault` makes it; with the ancestor.
    fn inherited_field_defaults(&mut self, members: &StructureFields) -> R<Vec<(Name, Name, Expr)>> {
        let (locals, fields, parent_fields) = self.default_fn_fields(members);
        let ancestors = &members.ancestors;
        let mut out = Vec::new();
        for &y in &parent_fields {
            let f = self.m.fdecl(self.m.fvar_id(y)).name;
            for i in 0..ancestors.len() {
                let a = ancestors[i].s;
                if !self.flat_fields(a).contains(&f) {
                    continue;
                }
                let Some(dfn) = self.default_fn_for_field(a, f) else { continue };
                let (us, args) = (ancestors[i].us.clone(), ancestors[i].args.clone());
                let Some(v) = self.instantiate_default_fn(dfn, &us, &args, &locals)? else { continue };
                let v = self.parents_as_ctors(v, ancestors);
                let typed: Vec<(Expr, Expr)> = fields.iter().map(|&x| {
                    let t = self.m.fdecl(self.m.fvar_id(x)).ty;
                    (x, self.parents_as_ctors(t, ancestors))
                }).collect();
                let v = self.default_fn_body(v, &typed)?;
                out.push((f, a, v));
            }
        }
        Ok(out)
    }

    /// `getDefaultFnForField?`: `projFn._default` for a field of `s` itself, else `s.f._default` (a default the
    /// structure overrides).
    fn default_fn_for_field(&mut self, s: Name, f: Name) -> Option<Name> {
        let proj = self.m.info().structures.get(&s).and_then(|si| si.field(f)).map(|fi| fi.proj_fn);
        let base = match proj {
            Some(p) => p,
            None => self.m.st().names.append(s, f),
        };
        let dfn = self.m.st().names.str(base, "_default");
        self.m.find(dfn).is_some().then_some(dfn)
    }

    /// `instantiateStructDefaultValueFn?` at the levels `us` and parameters `params`, each field binder taking the
    /// local of its name: the value without its `id` marker; `None` when it does not fit.
    fn instantiate_default_fn(&mut self, dfn: Name, us: &[Level], params: &[Expr], locals: &[(Name, Expr)]) -> R<Option<Expr>> {
        let lv = self.m.st().lv.list(us);
        let Some(mut v) = self.m.instantiate_value(dfn, lv) else { return Ok(None) };
        for &p in params {
            let E::Lam(_, _, _, b) = self.m.st_ref().get(v) else { return Ok(None) };
            v = self.m.st().instantiate1(b, p);
        }
        loop {
            match self.m.st_ref().get(v) {
                E::Lam(n, _, d, b) => {
                    let Some(&(_, x)) = locals.iter().find(|(m, _)| *m == n) else { return Ok(None) };
                    let xt = self.m.infer(x)?;
                    if !self.m.is_def_eq(xt, d)? {
                        return Ok(None);
                    }
                    v = self.m.st().instantiate1(b, x);
                }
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

    /// Lean's `withParent` for a direct `extends` entry.
    fn structure_parent(&mut self, p: &Syntax, class: bool, members: &mut StructureFields) -> R<(Name, Name, Expr)> {
        let t = self.elab_type(&p.arg(1))?;
        self.synthesize(Postpone::No)?;
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf(t);
        let (head, _) = self.m.st().app_args(t);
        let E::Const(pn, _) = self.m.st_ref().get(head) else { return err("expected a structure") };
        let proj = match p.arg(0).nargs() {
            0 => {
                let names = &self.m.st_ref().names;
                let last = names.last_str(names.erase_macro_scopes(pn)).unwrap_or_default().to_string();
                self.m.n(&format!("to{last}"))
            }
            _ => {
                let Some(raw) = p.arg(0).arg(0).ident_name() else { return err("parent projection name") };
                let names = &self.m.st_ref().names;
                let name = names.erase_macro_scopes(raw);
                if !names.prefix(name).is_anon() {
                    return err(format!("parent projection name '{}' must be atomic", names.display(name)));
                }
                name
            }
        };
        let bi = if class && self.m.info().classes.contains_key(&pn) { BI::Inst } else { BI::Default };
        let local = self.add_structure_parent(proj, t, bi, members)?;
        Ok((proj, pn, local))
    }

    /// Lean's `withStruct`: embed disjoint parents as subobjects. Construct a parent whose fields
    /// overlap existing ones by sharing those fields and copying only the remaining ones.
    fn add_structure_parent(&mut self, proj: Name, t: Expr, bi: BI, members: &mut StructureFields) -> R<Expr> {
        let t = self.m.whnf(t);
        let t = self.zeta_lets(t, &members.lets);
        let (head, args) = self.m.st_ref().app_args(t);
        let E::Const(s, us) = self.m.st_ref().get(head) else { return err("expected a structure") };
        let Some(si) = self.m.info().structures.get(&s).cloned() else {
            return err(format!("'{}' is not a structure", self.m.st_ref().names.display(s)));
        };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if let Some(x) = self.existing_structure_parent(proj, s, t, members)? {
            return Ok(x);
        }
        let flat = self.flat_fields(s);
        let elide = flat.is_empty() && !members.stored.is_empty();
        if !elide && flat.iter().all(|f| !members.names.contains(f)) {
            let x = self.m.push_local(proj, t, None, bi, false);
            members.stored.push(x);
            members.names.push(proj);
            self.struct_subobjects.push((proj, s));
            self.parent_fields(s, &us, &args, x, members)?;
            return Ok(x);
        }
        let Some((ctor, _, _)) = self.m.is_structure_like(s) else { return err("expected a structure constructor") };
        let ctor = self.m.st().cnst(ctor, &us);
        let ctor = self.m.st().apps(ctor, &args);
        let mut remaining = self.m.infer(ctor)?;
        let mut fields = Vec::new();
        for f in &si.fields {
            let E::Pi(_, _, ty, rest) = self.m.st_ref().get(remaining) else { return err("expected a constructor field") };
            let x = if f.subobject.is_some() {
                self.add_structure_parent(f.name, ty, f.bi, members)?
            } else {
                let ty = self.m.consume_type_annotations(ty);
                if let Some(x) = self.structure_field_local(members, f.name) {
                    let prior = self.m.fdecl(self.m.fvar_id(x)).ty;
                    if !self.m.is_def_eq(ty, prior)? {
                        return err(format!("field type mismatch for '{}'", self.m.st_ref().names.display(f.name)));
                    }
                    x
                } else {
                    let ty = self.zeta_lets(ty, &members.lets);
                    let ancestors: Vec<Name> = members.ancestors.iter().map(|p| p.s).collect();
                    let ty = self.reduce_field_projs(ty, &ancestors);
                    if self.m.info().protected.contains(&f.proj_fn) { self.struct_protected.push(f.name); }
                    let x = self.m.push_local(f.name, ty, None, f.bi, false);
                    members.names.push(f.name);
                    members.stored.push(x);
                    x
                }
            };
            fields.push(x);
            remaining = self.m.st().instantiate1(rest, x);
        }
        let value = self.m.st().apps(ctor, &fields);
        for p in si.parents.iter().filter(|p| !p.subobject) {
            let last = self.m.st_ref().names.last_str(p.proj_fn).expect("parent projection name").to_string();
            let f = self.m.n(&last);
            let pf = self.m.st().cnst(p.proj_fn, &us);
            let pf = self.m.st().apps(pf, &args);
            let v = self.m.st().app(pf, value);
            let ty = self.m.infer(v)?;
            self.add_structure_parent(f, ty, BI::Default, members)?;
        }
        let local = self.m.push_local(proj, t, Some(value), bi, false);
        let id = self.m.fvar_id(local);
        members.lets.push((id, value));
        members.names.push(proj);
        members.parent_lets.push(id);
        members.ancestors.push(Ancestor { s, us, args: args.to_vec(), local: Some(local), fields });
        Ok(local)
    }

    /// Lean's `withStruct` shares a parent already reached through another inheritance path.
    fn existing_structure_parent(&mut self, proj: Name, s: Name, t: Expr, members: &StructureFields) -> R<Option<Expr>> {
        if let Some(x) = self.structure_field_local(members, proj) {
            let id = self.m.fvar_id(x);
            let parent = members.parent_lets.contains(&id) || self.struct_subobjects.iter().any(|&(f, _)| f == proj);
            if !parent {
                return err(format!("parent projection '{}' conflicts with a field", self.m.st_ref().names.display(proj)));
            }
            let prior = self.m.fdecl(id).ty;
            if !self.m.is_def_eq(t, prior)? {
                return err(format!("parent type mismatch for '{}'", self.m.st_ref().names.display(proj)));
            }
            return Ok(Some(x));
        }
        if members.ancestors.iter().any(|p| p.s == s && p.local.is_some()) {
            return err(format!("parent '{}' has a different projection name", self.m.st_ref().names.display(s)));
        }
        Ok(None)
    }

    /// The fields of structure `s` (at universes `us` and parameters `args`) of the value `x`, as locals valued by
    /// their projections, those of its subobjects after them.
    fn parent_fields(
        &mut self,
        s: Name,
        us: &[Level],
        args: &[Expr],
        x: Expr,
        members: &mut StructureFields,
    ) -> R<()> {
        let me = members.ancestors.len();
        members.ancestors.push(Ancestor { s, us: us.to_vec(), args: args.to_vec(), local: Some(x), fields: Vec::new() });
        let si = self.m.info().structures.get(&s).cloned().expect("a structure");
        for f in si.field_names.clone() {
            let fi = si.field(f).cloned().expect("a field of the structure");
            let pf = self.m.st().cnst(fi.proj_fn, us);
            let pf = self.m.st().apps(pf, args);
            let v = self.m.st().app(pf, x);
            let t = self.m.infer(v)?;
            let t = self.m.instantiate_mvars(t);
            if let Some(sub) = fi.subobject
                && let Some(y) = self.existing_structure_parent(f, sub, t, members)?
            {
                members.ancestors[me].fields.push(y);
                continue;
            }
            let y = self.m.push_local(f, t, Some(v), BI::Default, false);
            members.lets.push((self.m.fvar_id(y), v));
            members.ancestors[me].fields.push(y);
            members.names.push(f);
            if let Some(sub) = fi.subobject {
                let t = self.m.whnf(t);
                let (shead, sargs) = self.m.st().app_args(t);
                let E::Const(_, sus) = self.m.st_ref().get(shead) else { return err("expected a structure") };
                let sus: Vec<Level> = self.m.st_ref().lv.list_get(sus).to_vec();
                members.parent_lets.push(self.m.fvar_id(y));
                self.parent_fields(sub, &sus, &sargs, y, members)?;
            }
        }
        let copied: Vec<Name> = si.parents.iter().filter(|p| !p.subobject).map(|p| p.proj_fn).collect();
        for proj in copied {
            self.copied_parent_let(proj, us, args, &mut members.lets, &mut members.names, &mut members.parent_lets, 0);
            self.copied_parent_ancestors(proj, us, args, &mut members.ancestors, 0);
        }
        Ok(())
    }

    /// Lean's `withStruct` for a parent that is not a subobject (`goParents`): the local `toP` valued by `P.mk` of the
    /// locals of its fields, after the same for its own such parents; a local instance when `P` is a class, so the
    /// later fields' instances are found as it. `None` when `P` depends on the structure's value or a field of `P` has
    /// no local.
    #[allow(clippy::too_many_arguments)]
    fn copied_parent_let(
        &mut self,
        proj: Name,
        us: &[Level],
        args: &[Expr],
        lets: &mut Vec<(u32, Expr)>,
        taken: &mut Vec<Name>,
        subobject_lets: &mut Vec<u32>,
        depth: u32,
    ) -> Option<Expr> {
        if depth > 64 {
            return None;
        }
        let last = self.m.st_ref().names.last_str(proj)?.to_string();
        let name = self.m.n(&last);
        if let Some(&(id, _)) = lets.iter().find(|&&(id, _)| self.m.fdecl(id).name == name) {
            return Some(self.m.st().fvar(id));
        }
        if taken.contains(&name) {
            return None;
        }
        let (b, bus, bargs) = self.parent_struct_of(proj, us, args)?;
        let si = self.m.info().structures.get(&b).cloned()?;
        let mut vals = Vec::new();
        for f in si.field_names.clone() {
            let found = lets.iter().find(|&&(id, _)| self.m.fdecl(id).name == f).map(|&(id, _)| id);
            let v = match found {
                Some(id) => self.m.st().fvar(id),
                None => {
                    let fi = si.field(f)?.clone();
                    fi.subobject?;
                    self.copied_parent_let(fi.proj_fn, &bus, &bargs, lets, taken, subobject_lets, depth + 1)?
                }
            };
            vals.push(v);
        }
        for p in si.parents.iter().filter(|p| !p.subobject).map(|p| p.proj_fn).collect::<Vec<_>>() {
            self.copied_parent_let(p, &bus, &bargs, lets, taken, subobject_lets, depth + 1);
        }
        let Kind::Induct { ctors, .. } = self.m.env().get(b)?.kind.clone() else { return None };
        let ctor = self.m.st().cnst(ctors[0], &bus);
        let ctor = self.m.st().apps(ctor, &bargs);
        let v = self.m.st().apps(ctor, &vals);
        let t = self.m.st().cnst(b, &bus);
        let t = self.m.st().apps(t, &bargs);
        let y = self.m.push_local(name, t, Some(v), BI::Default, false);
        let id = self.m.fvar_id(y);
        lets.push((id, v));
        taken.push(name);
        subobject_lets.push(id);
        Some(y)
    }

    /// `withStructFields` through a parent that is not a subobject (its fields copied): the parent the projection
    /// `proj` of a structure at `us` and `args` gives, then all its parents in turn.
    fn copied_parent_ancestors(&mut self, proj: Name, us: &[Level], args: &[Expr], ancestors: &mut Vec<Ancestor>, depth: u32) {
        if depth > 64 {
            return;
        }
        let Some((b, bus, bargs)) = self.parent_struct_of(proj, us, args) else { return };
        ancestors.push(Ancestor { s: b, us: bus.clone(), args: bargs.clone(), local: None, fields: Vec::new() });
        let parents: Vec<Name> = self.m.info().structures.get(&b).map(|si| si.parents.iter().map(|p| p.proj_fn).collect()).unwrap_or_default();
        for p in parents {
            self.copied_parent_ancestors(p, &bus, &bargs, ancestors, depth + 1);
        }
    }

    /// The parent structure, at its universes and parameters, of the parent projection `proj` of a structure at `us`
    /// and `args`; `None` when it depends on the structure's value.
    fn parent_struct_of(&mut self, proj: Name, us: &[Level], args: &[Expr]) -> Option<(Name, Vec<Level>, Vec<Expr>)> {
        let c = self.m.find(proj)?.clone();
        let mut t = self.m.st().instantiate_lparams(c.ty, &c.lparams, us);
        for &a in args {
            let E::Pi(_, _, _, b) = self.m.st_ref().get(t) else { return None };
            t = self.m.st().instantiate1(b, a);
        }
        let E::Pi(_, _, _, b) = self.m.st_ref().get(t) else { return None };
        if self.m.st_ref().has_loose_bvar(b, 0) {
            return None;
        }
        let t = self.m.st().lower_loose(b, 1, 1);
        let t = self.m.whnf(t);
        let (h, bargs) = self.m.st().app_args(t);
        let E::Const(bn, bus) = self.m.st_ref().get(h) else { return None };
        if !self.m.info().structures.contains_key(&bn) {
            return None;
        }
        let bus = self.m.st_ref().lv.list_get(bus).to_vec();
        Some((bn, bus, bargs.to_vec()))
    }

    /// `t` with the parents' field locals replaced by their values, latest first.
    fn zeta_lets(&mut self, t: Expr, lets: &[(u32, Expr)]) -> Expr {
        let mut t = self.m.instantiate_mvars(t);
        for &(id, v) in lets.iter().rev() {
            let a = self.m.st().abstract_fvars(t, &[id]);
            t = self.m.st().instantiate1(a, v);
        }
        t
    }

    /// `t` with its metavariables instantiated; an error naming `n` when one is left (Lean's
    /// `ensureNoUnassignedMVars`).
    fn closed_type(&mut self, t: Expr, n: Name) -> R<Expr> {
        let t = self.m.instantiate_mvars(t);
        if self.m.st_ref().ex.has_any_mvar(t) {
            return err(format!("failed to infer universe levels in '{}'", self.m.st_ref().names.display(n)));
        }
        Ok(t)
    }

    /// The first `n` binders of the function `v` implicit (`addDefaults`' parameters).
    fn lambda_implicit(&mut self, v: Expr, n: usize) -> Expr {
        if n == 0 {
            return v;
        }
        let E::Lam(x, _, d, b) = self.m.st_ref().get(v) else { return v };
        let b = self.lambda_implicit(b, n - 1);
        self.m.st().lam(x, BI::Implicit, d, b)
    }

    /// The first `n` binders of `t`, explicit ones made implicit.
    fn explicit_to_implicit(&mut self, t: Expr, n: usize) -> Expr {
        if n == 0 {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.explicit_to_implicit(b, n - 1);
        let bi = if bi == BI::Default { BI::Implicit } else { bi };
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `inferResultingUniverse`: when the type's resulting universe `u` is `?r + k` for an unassigned `?r`,
    /// `?r := 0` for a proposition candidate (`isPropCandidate`), otherwise the least `?r` meeting the constraints
    /// the constructors' fields give (`collectUniverseConstraints`), and `1 ≤ ?r` when `k = 0`, but those `u`
    /// already meets.
    fn infer_resulting_universe(&mut self, ty: Expr, header: Expr, ind: u32, ctors: &[(Name, Expr)], promoted: usize) -> R<(Level, Option<(u32, Level)>)> {
        let mut r = ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(r) {
            r = b;
        }
        let E::Sort(u) = self.m.st_ref().get(r) else { unreachable!("the header ends in a sort") };
        let u = self.m.instantiate_level(u);
        let un = self.m.normalize_level(u);
        if let LNode::MVar(m) = self.m.st_ref().lv.get(un)
            && self.is_prop_candidate(ind, ctors, promoted)?
        {
            self.m.lassign_set(m, LevelStore::ZERO);
            return Ok((LevelStore::ZERO, None));
        }
        // `processResultingUniverseForInference`: `?r + k`.
        let (mut base, mut k) = (un, 0i64);
        while let LNode::Succ(l) = self.m.st_ref().lv.get(base) {
            base = l;
            k += 1;
        }
        let LNode::MVar(m) = self.m.st_ref().lv.get(base) else {
            return Ok((un, None));
        };
        // The level metavariables of the type former, its parameters' included, which fields may mention as
        // constraints.
        let mut type_lmvars = Vec::new();
        let tyi = self.m.instantiate_mvars(header);
        self.collect_level_mvars(tyi, &mut type_lmvars, &mut rustc_hash::FxHashSet::default());
        let mut acc: Vec<(Level, i64)> = Vec::new();
        let lctx = self.m.lctx();
        for (_, t) in ctors {
            let mut t = *t;
            let mut i = 0;
            while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
                let d = self.m.instantiate_mvars(d);
                let h = self.m.push_local(x, d, None, bi, false);
                t = self.m.st().instantiate1(b, h);
                i += 1;
                if i <= promoted {
                    continue;
                }
                let l = self.m.get_level(d)?;
                let l = self.m.instantiate_level(l);
                let l = self.m.normalize_level(l);
                self.acc_level(l, m, k, &type_lmvars, &mut acc)?;
            }
        }
        self.m.set_lctx(lctx);
        if k == 0 {
            push_min(&mut acc, LevelStore::ZERO, -1);
        }
        let mut inferred = LevelStore::ZERO;
        for &(l, off) in &acc {
            let ideal = self.m.st().lv.add_offset(l, (k - off).max(0) as u64);
            let st = self.m.st();
            if st.lv.geq(&st.names, u, ideal) {
                continue;
            }
            let lifted = self.m.st().lv.add_offset(l, (-off).max(0) as u64);
            inferred = self.m.st().lv.max(inferred, lifted);
        }
        let inferred = self.m.normalize_level(inferred);
        let result = self.m.st().lv.add_offset(inferred, k as u64);
        Ok((result, Some((m, inferred))))
    }

    /// Lean's `propagateUniversesToConstructors`: with the resulting universe simplified to `r + k`
    /// (`simplifyResultingUniverse`), each level metavariable `?v` of a field with the sole constraint `?v ≤ r + k'`
    /// is `r + k'` when that is the unique solution: `k' = 0`, or `k' = 1` for a field that must not be a proof.
    fn propagate_universes_to_ctors(&mut self, u: Level, ctors: &[(Name, Expr)], promoted: usize) -> R<()> {
        if u == LevelStore::ZERO {
            return Ok(());
        }
        let u = self.simplify_resulting_universe(u);
        let (mut r, mut k) = (u, 0i64);
        while let LNode::Succ(l) = self.m.st_ref().lv.get(r) {
            r = l;
            k += 1;
        }
        if !matches!(self.m.st_ref().lv.get(r), LNode::Param(_) | LNode::MVar(_) | LNode::Zero) {
            return Ok(());
        }
        let mut levels: Vec<(u32, i64)> = Vec::new();
        let mut lo: Vec<u32> = Vec::new();
        let lctx = self.m.lctx();
        for (_, t) in ctors {
            let mut t = *t;
            let mut i = 0;
            while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
                let d = self.m.instantiate_mvars(d);
                let h = self.m.push_local(x, d, None, bi, false);
                t = self.m.st().instantiate1(b, h);
                i += 1;
                if i <= promoted {
                    continue;
                }
                let v = self.m.get_level(d)?;
                let v = self.m.instantiate_level(v);
                let v = self.m.normalize_level(v);
                self.extract_level_constraints(v, r, k, 1, &mut levels, &mut lo);
            }
        }
        self.m.set_lctx(lctx);
        for (v, k2) in levels {
            if k2 == if lo.contains(&v) { 1 } else { 0 } {
                let l = self.m.st().lv.add_offset(r, k2 as u64);
                self.m.lassign_set(v, l);
            }
        }
        Ok(())
    }

    /// `extractConstraints`: the constraints `v ≤ r + k` gives on the level metavariables of `v`.
    fn extract_level_constraints(&mut self, v: Level, r: Level, k: i64, lo: u32, levels: &mut Vec<(u32, i64)>, los: &mut Vec<u32>) {
        if !self.m.st_ref().lv.has_mvar(v) {
            return;
        }
        match self.m.st_ref().lv.get(v) {
            LNode::Zero | LNode::Param(_) => {}
            LNode::Succ(_) => {
                let (mut b, mut off) = (v, 0i64);
                while let LNode::Succ(l) = self.m.st_ref().lv.get(b) {
                    b = l;
                    off += 1;
                }
                self.extract_level_constraints(b, r, k - off, 0, levels, los);
            }
            LNode::Max(a, b) => {
                self.extract_level_constraints(a, r, k, lo, levels, los);
                self.extract_level_constraints(b, r, k, lo, levels, los);
            }
            LNode::IMax(a, b) => {
                if lo > 0 {
                    self.extract_level_constraints(a, r, k, lo, levels, los);
                }
                self.extract_level_constraints(b, r, k, lo, levels, los);
            }
            LNode::MVar(m) => {
                if v != r {
                    match levels.iter_mut().find(|(x, _)| *x == m) {
                        Some(e) => e.1 = e.1.min(k),
                        None => levels.push((m, k)),
                    }
                    if lo > 0 && !los.contains(&m) {
                        los.push(m);
                    }
                }
            }
        }
    }

    /// Lean's `simplifyResultingUniverse`: a level equal to `u` at infinity, the `max` of its varying parts
    /// (metavariables and parameters) with their largest offsets, or of its constants when none varies.
    fn simplify_resulting_universe(&mut self, u: Level) -> Level {
        let mut acc: Vec<(Level, u64)> = Vec::new();
        self.simplify_universe_acc(u, 0, &mut acc);
        self.germ_max(acc)
    }

    fn simplify_universe_acc(&mut self, u: Level, offset: u64, acc: &mut Vec<(Level, u64)>) {
        let insert = |acc: &mut Vec<(Level, u64)>, l: Level, o: u64| match acc.iter_mut().find(|(x, _)| *x == l) {
            Some(e) => e.1 = e.1.max(o),
            None => acc.push((l, o)),
        };
        match self.m.st_ref().lv.get(u) {
            LNode::Zero | LNode::MVar(_) | LNode::Param(_) => insert(acc, u, offset),
            LNode::Succ(_) => {
                let (mut b, mut off) = (u, 0u64);
                while let LNode::Succ(l) = self.m.st_ref().lv.get(b) {
                    b = l;
                    off += 1;
                }
                self.simplify_universe_acc(b, offset + off, acc);
            }
            LNode::Max(a, b) => {
                self.simplify_universe_acc(a, offset, acc);
                self.simplify_universe_acc(b, offset, acc);
            }
            LNode::IMax(a, b) => {
                if b == LevelStore::ZERO {
                    insert(acc, LevelStore::ZERO, offset);
                } else if a == LevelStore::ZERO || self.m.st_ref().lv.is_never_zero(b) {
                    self.simplify_universe_acc(a, offset, acc);
                    self.simplify_universe_acc(b, offset, acc);
                } else {
                    let (mut acca, mut accb) = (Vec::new(), Vec::new());
                    self.simplify_universe_acc(a, 0, &mut acca);
                    self.simplify_universe_acc(b, 0, &mut accb);
                    let mut accab = accb.clone();
                    for &(l, o) in &acca {
                        insert(&mut accab, l, o);
                    }
                    let accab = self.simp_acc(accab);
                    if accab.iter().all(|(l, n)| accb.iter().any(|(m, k)| m == l && n <= k)) {
                        for (l, n) in accb {
                            insert(acc, l, n + offset);
                        }
                    } else {
                        let (ga, gb) = (self.germ_max(acca), self.germ_max(accb));
                        let im = self.m.st().lv.mk(LNode::IMax(ga, gb));
                        insert(acc, im, offset);
                    }
                }
            }
        }
    }

    /// `simpAcc`: the varying levels alone when there are any.
    fn simp_acc(&self, acc: Vec<(Level, u64)>) -> Vec<(Level, u64)> {
        let lv = &self.m.st_ref().lv;
        let varies = |l: Level| lv.has_mvar(l) || lv.has_param(l);
        if acc.iter().any(|&(l, _)| varies(l)) { acc.into_iter().filter(|&(l, _)| varies(l)).collect() } else { acc }
    }

    /// `germMax`: the `max` of the accumulated levels with their offsets.
    fn germ_max(&mut self, acc: Vec<(Level, u64)>) -> Level {
        let acc = self.simp_acc(acc);
        let mut r = LevelStore::ZERO;
        for (l, o) in acc {
            let l = self.m.st().lv.add_offset(l, o);
            r = if r == LevelStore::ZERO { l } else { self.m.st().lv.max(r, l) };
        }
        r
    }

    /// Lean's `accLevel`: the constraints `u ≤ ?r + off` gives, `max` and `imax` taken apart.
    fn acc_level(&mut self, u: Level, r: u32, off: i64, type_lmvars: &[u32], acc: &mut Vec<(Level, i64)>) -> R<()> {
        match self.m.st_ref().lv.get(u) {
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.acc_level(a, r, off, type_lmvars, acc)?;
                self.acc_level(b, r, off, type_lmvars, acc)
            }
            LNode::Param(_) => {
                push_min(acc, u, off);
                Ok(())
            }
            LNode::Succ(a) => self.acc_level(a, r, off - 1, type_lmvars, acc),
            LNode::Zero => {
                if off < 0 {
                    push_min(acc, LevelStore::ZERO, off);
                }
                Ok(())
            }
            LNode::MVar(i) => {
                if i == r {
                    if off < 0 {
                        return err("universe inference: a level inequality on the resulting universe is inconsistent");
                    }
                } else if type_lmvars.contains(&i) {
                    push_min(acc, u, off);
                } else if off < 0 {
                    push_min(acc, LevelStore::ZERO, off);
                }
                Ok(())
            }
        }
    }

    /// Lean's `checkParamOccs`: in a constructor's resulting type, each occurrence of the type `ind` applied to its
    /// parameters, each argument in a parameter's place unified with the parameter and replaced by it.
    fn check_param_occs(&mut self, t: Expr, ind: Expr, params: &[Expr]) -> R<Expr> {
        let mut cache = rustc_hash::FxHashMap::default();
        self.check_param_occs_go(t, ind, params, &mut cache)
    }

    fn check_param_occs_go(&mut self, e: Expr, ind: Expr, params: &[Expr], cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if f == ind {
            let mut args = args.to_vec();
            for (i, &p) in params.iter().enumerate().take(args.len()) {
                if args[i] != p && (self.m.st_ref().ex.lbr(args[i]) > 0 || !self.m.is_def_eq(p, args[i])?) {
                    return err(format!("Mismatched inductive type parameter in {}", self.show(e)));
                }
                args[i] = p;
            }
            if args.len() < params.len() {
                return err(format!("Missing parameter(s) in occurrence of inductive type: found {}", self.show(e)));
            }
            self.m.st().apps(f, &args)
        } else {
            match self.m.st_ref().get(e) {
                E::App(a, b) => {
                    let a = self.check_param_occs_go(a, ind, params, cache)?;
                    let b = self.check_param_occs_go(b, ind, params, cache)?;
                    self.m.st().app(a, b)
                }
                E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                    let d = self.check_param_occs_go(d, ind, params, cache)?;
                    let b = self.check_param_occs_go(b, ind, params, cache)?;
                    if matches!(self.m.st_ref().get(e), E::Lam(..)) { self.m.st().lam(x, bi, d, b) } else { self.m.st().pi(x, bi, d, b) }
                }
                E::Let(x, t, v, b, nd) => {
                    let t = self.check_param_occs_go(t, ind, params, cache)?;
                    let v = self.check_param_occs_go(v, ind, params, cache)?;
                    let b = self.check_param_occs_go(b, ind, params, cache)?;
                    self.m.st().mk(E::Let(x, t, v, b, nd))
                }
                E::MData(kv, b) => {
                    let b = self.check_param_occs_go(b, ind, params, cache)?;
                    self.m.st().mdata(kv, b)
                }
                E::Proj(s, i, b) => {
                    let b = self.check_param_occs_go(b, ind, params, cache)?;
                    self.m.st().mk(E::Proj(s, i, b))
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        Ok(r)
    }

    /// Lean's `reorderCtorArgs`: the leading arguments of a constructor's resulting type that are its own implicit,
    /// inaccessible, independent binders move to the front, named after the type former's binders.
    fn reorder_ctor_args(&mut self, cty: Expr, ind: Expr) -> R<Expr> {
        let lctx = self.m.lctx();
        let mut as_ = Vec::new();
        let mut t = cty;
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t);
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    break;
                }
                t = w;
            }
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            let d = self.m.st().instantiate_rev(d, &as_);
            as_.push(self.m.push_local(x, d, None, bi, false));
            t = b;
        }
        let ty = self.m.st().instantiate_rev(t, &as_);
        let (_, bs) = self.m.st().app_args(ty);
        let mut prefix: Vec<Expr> = Vec::new();
        for &b in bs.iter() {
            let Some(pos) = as_.iter().position(|&a| a == b) else { break };
            let id = self.m.fvar_id(b);
            let d = self.m.fdecl(id).clone();
            if d.bi == BI::Default || !self.m.st_ref().names.has_macro_scopes(d.name) {
                break;
            }
            let ids: Vec<u32> = as_.iter().map(|&a| self.m.fvar_id(a)).collect();
            if self.fvars_of(d.ty).iter().any(|y| ids.contains(y)) {
                break;
            }
            prefix.push(b);
            as_.remove(pos);
        }
        if prefix.is_empty() {
            self.m.set_lctx(lctx);
            return Ok(cty);
        }
        let n = prefix.len();
        prefix.extend(as_);
        let r = self.m.mk_forall(&prefix, ty)?;
        self.m.set_lctx(lctx);
        // `replaceArrowBinderNames`: the first binders named as the type former's.
        let ind_ty = self.m.infer(ind)?;
        let mut names = Vec::new();
        let mut it = self.m.instantiate_mvars(ind_ty);
        while let E::Pi(x, _, _, b) = self.m.st_ref().get(it) {
            names.push(x);
            it = b;
        }
        Ok(self.rename_arrow_binders(r, &names[..n.min(names.len())]))
    }

    fn rename_arrow_binders(&mut self, t: Expr, names: &[Name]) -> Expr {
        let Some((&n, rest)) = names.split_first() else { return t };
        let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.rename_arrow_binders(b, rest);
        self.m.st().pi(n, bi, d, b)
    }

    /// Lean's `fixedIndicesToParams` for one type: how many of the leading indices of `ty` (the type former's type
    /// after its parameters) every constructor keeps fixed, as its leading fields of the same types
    /// (`computeFixedIndexBitMask`, `isDomainDefEq`).
    fn fixed_indices_to_params(&mut self, ty: Expr, ind: Expr, ctors: &[(Name, Expr)]) -> R<usize> {
        let nparams = {
            let t = self.m.infer(ind)?;
            let mut t = self.m.instantiate_mvars(t);
            let mut n = 0;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                n += 1;
                t = b;
            }
            let mut k = 0;
            let mut t = ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                k += 1;
                t = b;
            }
            n - k
        };
        let nindices = {
            let mut k = 0;
            let mut t = ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                k += 1;
                t = b;
            }
            k
        };
        if nindices == 0 {
            return Ok(0);
        }
        let arity = nparams + nindices;
        let lctx = self.m.lctx();
        let mut mask = vec![true; nindices];
        for (_, cty) in ctors {
            let mut fields = Vec::new();
            let mut t = self.m.instantiate_mvars(*cty);
            loop {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    let w = self.m.whnf(t);
                    if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                        break;
                    }
                    t = w;
                }
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
                let h = self.m.push_local(x, d, None, bi, false);
                fields.push(h);
                t = self.m.st().instantiate1(b, h);
            }
            let (_, targs) = self.m.st().app_args(t);
            for j in 0..nindices {
                if !(j < fields.len() && targs.get(nparams + j) == Some(&fields[j])) {
                    mask[j] = false;
                }
            }
            for &x in &fields {
                let xt = self.m.fdecl(self.m.fvar_id(x)).ty;
                let xt = self.m.instantiate_mvars(xt);
                let mut occs = Vec::new();
                self.ind_occurrences(xt, ind, &mut occs, &mut rustc_hash::FxHashSet::default());
                for e in occs {
                    let (_, eargs) = self.m.st().app_args(e);
                    for i in nparams..arity {
                        if i >= eargs.len() || i >= targs.len() || eargs[i] != targs[i] {
                            mask[i - nparams] = false;
                        }
                    }
                }
            }
        }
        self.m.set_lctx(lctx);
        if !mask.contains(&true) {
            return Ok(0);
        }
        let mut types: Vec<Expr> = Vec::new();
        for (_, cty) in ctors {
            let t = self.m.instantiate_mvars(*cty);
            types.push(self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t)));
        }
        let mut t = ty;
        let mut i = 0;
        'go: while i < nindices && mask[i] {
            let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { break };
            for &tt in &types {
                let E::Pi(_, _, d2, _) = self.m.st_ref().get(tt) else { break 'go };
                if !self.m.is_def_eq(d2, d)? {
                    break 'go;
                }
            }
            let a = self.m.push_local(x, d, None, BI::Default, false);
            t = self.m.st().instantiate1(b, a);
            for tt in types.iter_mut() {
                let E::Pi(_, _, _, body) = self.m.st_ref().get(*tt) else { unreachable!() };
                let body = self.m.st().instantiate1(body, a);
                *tt = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(body));
            }
            i += 1;
        }
        self.m.set_lctx(lctx);
        Ok(i)
    }

    /// The subterms of `e` headed by `ind`, outermost ones only (`forEachWhere (stopWhenVisited := true)`).
    fn ind_occurrences(&mut self, e: Expr, ind: Expr, out: &mut Vec<Expr>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if !seen.insert(e) {
            return;
        }
        let (f, _) = self.m.st_ref().app_args(e);
        if f == ind {
            out.push(e);
            return;
        }
        match self.m.st_ref().get(e) {
            E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => {
                self.ind_occurrences(a, ind, out, seen);
                self.ind_occurrences(b, ind, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.ind_occurrences(t, ind, out, seen);
                self.ind_occurrences(v, ind, out, seen);
                self.ind_occurrences(b, ind, out, seen);
            }
            E::MData(_, b) | E::Proj(_, _, b) => self.ind_occurrences(b, ind, out, seen),
            _ => {}
        }
    }

    /// Lean's `isPropCandidate`: one constructor, with fields, all of them proofs that do not mention the type.
    fn is_prop_candidate(&mut self, ind: u32, ctors: &[(Name, Expr)], promoted: usize) -> R<bool> {
        if ctors.len() != 1 {
            return Ok(false);
        }
        let lctx = self.m.lctx();
        let mut t = ctors[0].1;
        let mut fields = 0;
        let mut all = true;
        let mut i = 0;
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let d = self.m.instantiate_mvars(d);
            let h = self.m.push_local(x, d, None, bi, false);
            t = self.m.st().instantiate1(b, h);
            i += 1;
            if i <= promoted {
                continue;
            }
            if !self.m.is_prop(d) || self.fvars_of(d).contains(&ind) {
                all = false;
            }
            fields += 1;
        }
        self.m.set_lctx(lctx);
        Ok(all && fields > 0)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `Expr.inferImplicit n considerRange`: of the first `n` binders of `t`, the explicit ones a later
    /// explicit binder's type, or the result, mentions made implicit.
    pub(super) fn infer_implicit(&mut self, t: Expr, n: usize) -> Expr {
        if n == 0 {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.infer_implicit(b, n - 1);
        let bi = if bi == BI::Default && self.loose_in_explicit_domain(b, 0) { BI::Implicit } else { bi };
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `hasLooseBVarInExplicitDomain e i (considerRange := true)`.
    fn loose_in_explicit_domain(&self, e: Expr, i: u32) -> bool {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Pi(_, bi, d, b) => (st.has_loose_bvar(d, i) && (bi == BI::Default || self.loose_in_explicit_domain(b, 0)))
                || self.loose_in_explicit_domain(b, i + 1),
            _ => st.has_loose_bvar(e, i),
        }
    }

    /// Lean's `mkProjections` for the structure `s`: per field of its constructor, `s.f : ∀ params (self : s params),
    /// T` valued `fun params self => self.i` (the kernel projection), a theorem for a proof, a definition with
    /// `abbrev` hints otherwise; `self` instance-implicit for a class. The later fields' types mention the earlier
    /// projections. Each declaration is added before the next field is processed; data projections of a non-class
    /// are reducible.
    pub(super) fn mk_projections(&mut self, s: Name, class: bool, exported: crate::modules::Exported) -> R<Vec<Name>> {
        let Some(info) = self.m.env().get(s).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let Some(ctor) = self.m.env().get(ctors[0]).cloned() else { return err("no constructor") };
        let np = nparams as usize;
        let lvls: Vec<Level> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let lctx = self.m.lctx();
        let mut params = Vec::new();
        let mut t = ctor.ty;
        for _ in 0..np {
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("the constructor's parameters") };
            let h = self.m.push_local(x, d, None, bi, false);
            params.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        // The parameters' binder kinds: inferred again but for instance-implicit ones (implicit for a class) and
        // out-parameters (implicit).
        let mut bis = Vec::new();
        for &p in &params {
            let d = self.m.fdecl(self.m.fvar_id(p)).clone();
            let head = self.m.st().app_args(d.ty).0;
            let out = matches!(self.m.st_ref().get(head), E::Const(n, _) if self.m.st_ref().names.display(n) == "outParam");
            bis.push(if d.bi != BI::Inst && !out {
                BI::Default
            } else if d.bi == BI::Inst && class {
                BI::Implicit
            } else {
                d.bi
            });
        }
        let k = self.m.st().cnst(s, &lvls);
        let self_ty = self.m.st().apps(k, &params);
        let sn = self.m.n("self");
        let me = self.m.push_local(sn, self_ty, None, if class { BI::Inst } else { BI::Default }, false);
        let mut args = params.clone();
        args.push(me);
        let mut out = Vec::new();
        let mut i = 0u32;
        while let E::Pi(f, _, d, b) = self.m.st_ref().get(t) {
            // The projection's type is the field's without its auto-param annotation.
            let d = self.m.consume_type_annotations(d);
            let d = self.m.st().strip_mdata(d);
            let is_prop = self.m.is_prop(d);
            let name = self.m.st().names.append(s, f);
            let name = if self.struct_private.contains(&f) { self.mk_private_name(name) } else { name };
            let ty = self.m.mk_forall(&args, d)?;
            let ty = self.with_binder_infos(ty, &bis);
            let ty = self.infer_implicit(ty, np);
            let ty = if let Some((_, ovs)) = self.struct_param_overrides.iter().find(|(fname, _)| *fname == f) {
                let ovs = ovs.clone();
                self.update_forall_binder_infos(ty, 0, &ovs)
            } else {
                ty
            };
            let pv = self.m.st().mk(E::Proj(s, i, me));
            let value = self.m.mk_lambda(&args, pv)?;
            let value = self.with_lambda_binder_infos(value, &bis);
            let kind = match (is_prop, info.unsafe_) {
                (true, false) => Kind::Thm { value },
                (true, true) => Kind::Opaque { value },
                (false, _) => Kind::Def { value, hints: crate::env::Hints::Abbrev },
            };
            let c = Const { name, lparams: info.lparams.clone(), ty, kind, unsafe_: info.unsafe_ };
            // Later fields can refer to this projection in their types. A `protected` field's projection is protected.
            let tags: &[&str] = match (!is_prop && !class, self.struct_protected.contains(&f)) {
                (true, true) => &["reducible", "protected"],
                (true, false) => &["reducible"],
                (false, true) => &["protected"],
                (false, false) => &[],
            };
            self.add_derived(c, exported, tags)?;
            out.push(name);
            let pf = self.m.st().cnst(name, &lvls);
            let proj = self.m.st().apps(pf, &args);
            t = self.m.st().instantiate1(b, proj);
            i += 1;
        }
        self.m.set_lctx(lctx);
        Ok(out)
    }

    /// Lean's `mkCoercionToCopiedParent`: substitute the child projections for the parent's
    /// constructor fields and reduce the result to field normal form.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn add_copied_parent_projection(
        &mut self, s: Name, proj: Name, parent: Name, terms: [Expr; 2], fields: &[Name], ancestors: &[Name],
        class: bool, exported: crate::modules::Exported,
    ) -> R<()> {
        let info = self.m.env().get(s).cloned().expect("a structure");
        let universes: Vec<_> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (params, _) = self.m.forall_telescope_reducing(info.ty);
            let h = self.m.st().cnst(s, &universes);
            let source_ty = self.m.st().apps(h, &params);
            let name = self.m.n("self");
            let source = self.m.push_local(name, source_ty, None, BI::Default, false);
            let mut binders = params.clone();
            binders.push(source);
            let mut args = params.clone();
            for &field in fields {
                let head = self.m.st().cnst(field, &universes);
                args.push(self.m.st().apps(head, &binders));
            }
            let [ty, value] = terms;
            let ty = self.m.st().beta(ty, &args);
            let ty = self.reduce_field_projs(ty, ancestors);
            let ty = self.eta_struct_reduce(ty, ancestors)?;
            let is_prop = self.m.is_prop(ty);
            let mut ty = self.m.mk_forall(&[source], ty)?;
            let instance = class && self.m.info().classes.contains_key(&parent);
            if instance {
                ty = self.with_binder_infos(ty, &[BI::Inst]);
            }
            let ty = self.m.mk_forall(&params, ty)?;
            let ty = self.infer_implicit(ty, params.len());
            let value = self.m.st().beta(value, &args);
            let value = self.reduce_field_projs(value, ancestors);
            let value = self.eta_struct_reduce(value, ancestors)?;
            let value = self.m.mk_lambda(&binders, value)?;
            let kind = match (is_prop, info.unsafe_) {
                (true, false) => Kind::Thm { value },
                (true, true) => Kind::Opaque { value },
                (false, _) => Kind::Def { value, hints: crate::env::Hints::Abbrev },
            };
            let tags: &[&str] = if !is_prop && !instance { &["reducible"] } else { &[] };
            let c = Const { name: proj, lparams: info.lparams.clone(), ty, kind, unsafe_: info.unsafe_ };
            self.add_derived(c, exported, tags)?;
            if !is_prop {
                self.compile_later(&[proj]);
                self.lean_meta_compile()?;
            }
            Ok(())
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `t` with its first binders' kinds `bis`.
    fn with_binder_infos(&mut self, t: Expr, bis: &[BI]) -> Expr {
        let Some((&bi, rest)) = bis.split_first() else { return t };
        let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.with_binder_infos(b, rest);
        self.m.st().pi(x, bi, d, b)
    }

    /// `t` with binder at index `idx` updated to `bi` for each `(idx, bi)` in `ovs` (`updateForallBinderInfos`).
    fn update_forall_binder_infos(&mut self, t: Expr, pos: usize, ovs: &[(usize, BI)]) -> Expr {
        if ovs.iter().all(|&(idx, _)| idx < pos) {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let new_bi = ovs.iter().find(|&&(idx, _)| idx == pos).map_or(bi, |&(_, b)| b);
        let b = self.update_forall_binder_infos(b, pos + 1, ovs);
        self.m.st().pi(x, new_bi, d, b)
    }

    fn with_lambda_binder_infos(&mut self, t: Expr, bis: &[BI]) -> Expr {
        let Some((&bi, rest)) = bis.split_first() else { return t };
        let E::Lam(x, _, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.with_lambda_binder_infos(b, rest);
        self.m.st().lam(x, bi, d, b)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `mkFlatCtor`: `s.mk._flat_ctor := fun params fields => s.mk params fields`, the parameters with the
    /// header's binder kinds and the fields with theirs, its type's parameters implicit where inferable. A subobject
    /// field `toP` (of `subobjects`) contributes the fields of `P`'s flat constructor in its place and its value
    /// `P.mk …` as the constructor's argument; the result is in Lean's field normal form over `ancestors`.
    pub(super) fn mk_flat_ctor(&mut self, s: Name, subobjects: &[(Name, Name)], ancestors: &[Name]) -> R<Const> {
        let Some(info) = self.m.env().get(s).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let Some(ctor) = self.m.env().get(ctors[0]).cloned() else { return err("no constructor") };
        let np = nparams as usize;
        let lvls: Vec<Level> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let lctx = self.m.lctx();
        // The parameters with the header's binder kinds.
        let mut header_bis = Vec::new();
        let mut t = info.ty;
        for _ in 0..np {
            let E::Pi(_, bi, _, b) = self.m.st_ref().get(t) else { unreachable!("the type's parameters") };
            header_bis.push(bi);
            t = b;
        }
        let mut xs = Vec::new();
        let mut t = ctor.ty;
        for &bi in header_bis.iter() {
            let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { unreachable!("the constructor's parameters") };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        let mut fields = Vec::new();
        let mut args = xs.clone();
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let x = self.m.st().names.erase_macro_scopes(x);
            let v = match subobjects.iter().find(|&&(proj, _)| proj == x) {
                Some(&(_, p)) => self.flat_parent_fields(p, d, &mut fields)?,
                None => {
                    let h = self.m.push_local(x, d, None, bi, false);
                    fields.push(h);
                    h
                }
            };
            args.push(v);
            t = self.m.st().instantiate1(b, v);
        }
        let k = self.m.st().cnst(ctor.name, &lvls);
        let app = self.m.st().apps(k, &args);
        let mut bs = xs;
        bs.extend(&fields);
        let value = self.m.mk_lambda(&bs, app)?;
        let value = self.reduce_field_projs(value, ancestors);
        let ty = self.m.infer(value)?;
        let ty = self.infer_implicit(ty, np);
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ctor.name, "_flat_ctor");
        Ok(Const { name, lparams: info.lparams.clone(), ty, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev }, unsafe_: info.unsafe_ })
    }

    /// The fields of the parent `p` at the subobject type `ty` (`p` applied to its parameters), as locals pushed onto
    /// `fields` with the binders of `p`'s flat constructor, and the parent's value in them.
    fn flat_parent_fields(&mut self, p: Name, ty: Expr, fields: &mut Vec<Expr>) -> R<Expr> {
        let (head, params) = self.m.st().app_args(ty);
        let E::Const(_, us) = self.m.st_ref().get(head) else { return err("a subobject field's type is not a structure") };
        let ctor = match self.m.find(p).map(|k| k.kind.clone()) {
            Some(Kind::Induct { ctors, .. }) => ctors.first().copied(),
            _ => None,
        };
        let flat = ctor.map(|c| self.m.st().names.str(c, "_flat_ctor"));
        let Some(c) = flat.and_then(|f| self.m.find(f).cloned()) else {
            return err(format!("parent `{}` has no flat constructor", self.m.st_ref().names.display(p)));
        };
        let Some(v) = c.value() else { return err("a flat constructor is not a definition") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let v = self.m.st().instantiate_lparams(v, &c.lparams, &us);
        let mut v = self.m.st().beta(v, &params);
        while let E::Lam(x, bi, d, b) = self.m.st_ref().get(v) {
            let h = self.m.push_local(x, d, None, bi, false);
            fields.push(h);
            v = self.m.st().instantiate1(b, h);
        }
        Ok(v)
    }

    /// Lean's `reduceFieldProjs`: applications of projection functions of the structures `ancestors` to their
    /// constructors reduced to the field, bottom-up, each result visited again.
    pub(super) fn reduce_field_projs(&mut self, e: Expr, ancestors: &[Name]) -> Expr {
        let mut cache = rustc_hash::FxHashMap::default();
        self.reduce_field_projs_go(e, ancestors, &mut cache)
    }

    fn reduce_field_projs_go(&mut self, e: Expr, ancestors: &[Name], cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                let f = self.reduce_field_projs_go(f, ancestors, cache);
                let args: Vec<Expr> = args.iter().map(|&a| self.reduce_field_projs_go(a, ancestors, cache)).collect();
                match self.field_proj_step(f, &args, ancestors) {
                    Some(r) => self.reduce_field_projs_go(r, ancestors, cache),
                    None => self.m.st().apps(f, &args),
                }
            }
            E::Lam(x, bi, t, b) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let v = self.reduce_field_projs_go(v, ancestors, cache);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().mk(E::Let(x, t, v, b, nd))
            }
            E::MData(kv, x) => {
                let x = self.reduce_field_projs_go(x, ancestors, cache);
                self.m.st().mk(E::MData(kv, x))
            }
            E::Proj(n, i, x) => {
                let x = self.reduce_field_projs_go(x, ancestors, cache);
                self.m.st().mk(E::Proj(n, i, x))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// `f args` reduced when `f` is a projection function of one of `ancestors` and its structure argument a full
    /// application of the constructor: the field applied to the remaining arguments, beta-reduced. Lean's structure
    /// instances state field types over the flat constructor, whose fields are bound variables that
    /// `instantiateBetaRevRange` beta-reduces where they are applied; the fields here are locals or those values.
    fn field_proj_step(&mut self, f: Expr, args: &[Expr], ancestors: &[Name]) -> Option<Expr> {
        let E::Const(c, _) = self.m.st_ref().get(f) else { return None };
        let p = self.m.info().projections.get(&c).copied()?;
        let Some(Kind::Ctor { induct, nparams, nfields, .. }) = self.m.find(p.ctor).map(|k| k.kind.clone()) else { return None };
        if !ancestors.contains(&induct) {
            return None;
        }
        let &major = args.get(p.nparams as usize)?;
        let (h, margs) = self.m.st_ref().app_args(major);
        if !matches!(self.m.st_ref().get(h), E::Const(k, _) if k == p.ctor) || margs.len() != (nparams + nfields) as usize {
            return None;
        }
        let field = margs[(p.nparams + p.i) as usize];
        Some(self.m.st().beta(field, &args[p.nparams as usize + 1..]))
    }
}

/// A constraint recorded at its lowest offset (Lean's `AccLevelState.push`).
fn push_min(acc: &mut Vec<(Level, i64)>, l: Level, off: i64) {
    match acc.iter_mut().find(|(m, _)| *m == l) {
        Some(e) => e.1 = e.1.min(off),
        None => acc.push((l, off)),
    }
}
