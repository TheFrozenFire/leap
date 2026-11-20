//! Lean's `inductive` and `structure` commands (`Lean.Elab.Inductive`, `Lean.Elab.Structure`, over
//! `Lean.Elab.MutualInductive`) for one inductive type: the header and the constructors elaborated under the
//! section variables, the parameters and the type as a local (`withInductiveLocalDecls`), the resulting universe
//! inferred (`inferResultingUniverse`), and the block's constants, the type's and its constructors', for the
//! kernel to declare. A structure's constructor is its fields'.
mod headers;
mod constructors;
mod universes;

use super::decl::Var;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// An inductive declaration and its recursive local name (`shortDeclName`).
pub(super) struct IndView<'a> {
    pub d: Syntax,
    pub ctors: Ctors<'a>,
    pub name: Name,
    pub short: Name,
    pub unsafe_: bool,
    pub explicitly_private: bool,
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

/// The open constructor field telescope and its updates to the shared header parameters.
struct Constructor {
    name: Name,
    ty: Expr,
    binders: Vec<(usize, BI)>,
}

/// An inherited structure at its universes and parameters, with its constructor-valued local.
struct Ancestor {
    s: Name,
    us: Vec<Level>,
    args: Vec<Expr>,
    local: Option<Expr>,
}

/// A direct parent and, when its fields share storage, its type and value abstracted over the constructor fields.
#[derive(Clone)]
pub(super) struct StructureParent {
    pub field: Name,
    pub structure: Name,
    pub copied: Option<[Expr; 2]>,
}

/// A structure member's state through constructor elaboration, prefinalization and finalization.
#[derive(Default)]
pub(super) struct StructureState {
    pub(super) class: bool,
    field_context: crate::meta::Ctx,
    fields: Vec<(Name, Expr)>,
    parent_types: Vec<Expr>,
    /// The subobject fields of the structure being elaborated (`toP`, `P`), in `extends` order.
    pub(super) subobjects: Vec<(Name, Name)>,
    pub(super) parents: Vec<StructureParent>,
    /// The default values of the structure being elaborated, by field (`addDefaults`): over the fields' locals
    /// while its constructor is elaborated, then closed over its parameters.
    pub(super) defaults: Vec<(Name, Expr)>,
    /// Inherited default values selected by the structure's resolution order, abstracted as `defaults`.
    pub(super) inherited_defaults: Vec<(Name, Expr)>,
    /// Tactic defaults for all constructor fields after resolving overrides and inheritance.
    resolved_tactics: rustc_hash::FxHashMap<Name, Name>,
    /// The auto-param tactics of the structure being elaborated, by field: their `S.x._autoParam` constants.
    pub(super) auto_params: Vec<(Name, Name)>,
    /// The fields of the structure being elaborated declared `protected`.
    pub(super) protected_fields: Vec<Name>,
    /// Parameter binder info overrides on projections of the structure being elaborated (`elabParamInfoUpdatesForField`),
    /// keyed by field name, each entry `(param_index, new_bi)`.
    pub(super) param_overrides: Vec<(Name, Vec<(usize, BI)>)>,
    /// The fields of the structure being elaborated declared `private`.
    private_fields: Vec<Name>,
}

pub(super) struct InductiveBlock {
    pub constants: Vec<Const>,
    pub structures: Vec<(Name, StructureState)>,
}

#[derive(Default)]
struct StructureFields {
    state: StructureState,
    stored: Vec<Expr>,
    /// Non-constructor locals and their expressions in the constructor telescope.
    replacements: Vec<(u32, Expr)>,
    names: Vec<Name>,
    ancestors: Vec<Ancestor>,
    parent_lets: Vec<u32>,
    inherited: usize,
}

impl<C: Core> Elab<C> {
    /// Lean's `elabInductiveViews` for the block `views` (a `mutual` block's inductive types, or one `inductive` or
    /// `structure`): its types, then their constructors in order. The types share the first header's parameters
    /// (`checkHeaders`), each header's own parameters checked against them; the indices every constructor of the
    /// block keeps fixed become parameters, the resulting universe is inferred from all the constructors.
    pub(super) fn elab_inductives(&mut self, views: &[IndView], vars: &[Var], unsafe_: bool) -> R<InductiveBlock> {
        self.aux_rec_decls.clear();
        self.section_fvars.clear();
        // The universe names: the scope's, those the section variables auto-bind, then the declaration's own
        // (`expandDeclId` inside `runTermElabM`), the same for every type.
        let decl_univs = |d: &Syntax| -> Vec<Name> {
            let us = d.arg(1).arg(1);
            if us.nargs() > 0 { us.arg(1).args().iter().filter_map(|u| u.ident_name()).collect() } else { Vec::new() }
        };
        let own = decl_univs(&views[0].d);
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
        for v in &views[1..] {
            let levels = decl_univs(&v.d);
            if levels != own {
                let mut first = self.level_names.clone();
                first.extend(&own);
                let mut current = self.level_names.clone();
                current.extend(levels);
                return self.inductive_level_name_mismatch(v.short, &current, views[0].short, &first);
            }
        }
        self.add_decl_univs(&own)?;
        self.section_fvars = vars.iter().map(|v| v.uid).zip(var_fvars[var_fvars.len() - vars.len()..].iter().copied()).collect();
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        let forbidden = self.auto_bound_forbidden.len();
        self.auto_bound_forbidden.extend(views.iter().map(|v| v.short));
        let result = self.inductive_headers(views);
        self.auto_bound_forbidden.truncate(forbidden);
        let checked = result?;
        let user_univs = self.level_names.clone();
        let (params, _) = self.forall_bounded(checked[0].ty, checked[0].params.len());
        let mut inds = Vec::with_capacity(views.len());
        let mut headers = Vec::with_capacity(views.len());
        let mut tys = Vec::with_capacity(views.len());
        let mut nindices_of = Vec::with_capacity(views.len());
        for (v, h) in views.iter().zip(checked) {
            for (&param, orig) in params.iter().zip(h.params) {
                let id = self.m.fvar_id(param);
                self.push_info_leaf(super::info_tree::Info::FVarAlias {
                    id, base: self.m.fvar_id(orig), user_name: self.m.fdecl(id).name,
                });
            }
            tys.push(self.instantiate_forall(h.ty, &params)?);
            headers.push(h.ty);
            nindices_of.push(h.nindices);
            let ind = self.m.push_local(v.short, h.ty, None, BI::Default, false);
            self.aux_rec_decls.push((self.m.fvar_id(ind), v.name));
            inds.push(ind);
        }
        let ind_ids: Vec<u32> = inds.iter().map(|&x| self.m.fvar_id(x)).collect();
        // The constructors (`elabCtors`): binders and type under the parameters, the type `I params` when omitted;
        // each is `∀ params, binders → type`.
        let mut ctors_of = Vec::with_capacity(views.len());
        let mut structures = Vec::new();
        for (vi, v) in views.iter().enumerate() {
            let (name, ind, nindices) = (v.name, inds[vi], nindices_of[vi]);
            let ind_params = self.m.st().apps(ind, &params);
            let mut ctors = Vec::new();
            let cs = match v.ctors {
                Ctors::Inductive(cs) => cs.args().to_vec(),
                Ctors::Structure { block, parents, class } => {
                    let (ctor, state) = self.structure_ctor(&params, block, parents, class, name, ind_params)?;
                    ctors.push(ctor);
                    structures.push((name, state));
                    Vec::new()
                }
            };
            for c in cs {
                let cmods = c.arg(2);
                let cname = self.inductive_ctor_name(v, &c, &cmods)?;
                let csig = c.arg(4);
                let (cbinders, binders) = self.elab_param_info_updates(&params, csig.arg(0).args(), &[])?;
                let cspec = csig.arg(1);
                let cty_stx = if cspec.kind() == self.k.type_spec {
                    Some(cspec.arg(1))
                } else if cspec.nargs() > 0 {
                    Some(cspec.arg(0).arg(1))
                } else {
                    None
                };
                let lctx = self.m.lctx();
                let exporting = self.exporting();
                if self.m.st_ref().names.is_private(cname) { self.set_exporting(false); }
                let result = self.with_auto_bound(|me| {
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
                        t = me.check_ctor_param_occs(t, &inds, &params)?;
                        let ctx = me.m.lctx();
                        let (_, result) = me.m.forall_telescope_reducing(t);
                        let result_check = me.check_ctor_result(cname, ind, result);
                        me.m.set_lctx(ctx);
                        result_check?;
                    }
                    me.synthesize(Postpone::No)?;
                    Ok((xs, t))
                });
                self.set_exporting(exporting);
                let ((xs, t), cautos) = result?;
                let mut t = t;
                let xs = self.add_auto_bound(cautos, xs, std::slice::from_mut(&mut t))?;
                // `extraCtorParams`: the type's unassigned metavariables become the first fields.
                let t0 = t;
                let xs = self.bind_unassigned_before(t0, xs, std::slice::from_mut(&mut t));
                let t = self.m.instantiate_mvars(t);
                let cty = self.m.mk_forall(&xs, t)?;
                let cty = self.reorder_ctor_args(cty, ind)?;
                self.m.set_lctx(lctx);
                ctors.push(Constructor { name: cname, ty: cty, binders });
            }
            ctors_of.push(ctors);
        }
        self.synthesize(Postpone::No)?;
        for h in headers.iter_mut() {
            *h = self.m.instantiate_mvars(*h);
        }
        for cs in ctors_of.iter_mut() {
            for c in cs.iter_mut() {
                c.ty = self.m.instantiate_mvars(c.ty);
            }
        }
        // `fixedIndicesToParams`: the prefix of the indices every constructor keeps fixed become parameters, the
        // same for every type of the block.
        let promoted = self.fixed_indices_to_params(params.len(), &tys, &nindices_of, &inds, &ctors_of)?;
        let mut used_terms = headers.clone();
        used_terms.extend(ctors_of.iter().flatten().map(|c| c.ty));
        for (_, state) in &structures {
            used_terms.extend(state.fields.iter().map(|&(_, ty)| ty));
            used_terms.extend(state.defaults.iter().chain(&state.inherited_defaults).map(|&(_, value)| value));
        }
        let used = self.used_vars(&var_ids, &used_terms);
        let used: Vec<_> = var_ids.into_iter().filter(|x| used.contains(x)).collect();
        for header in &mut headers {
            *header = self.m.mk_binding(false, &used, *header, false)?;
            *header = self.m.instantiate_mvars(*header);
        }
        let exporting = self.exporting();
        self.set_exporting(false);
        let checked = self.infer_inductive_universes(&mut headers, &mut ctors_of, &structures, &inds, promoted, views);
        self.set_exporting(exporting);
        checked?;
        let mut types = headers.clone();
        types.extend(ctors_of.iter().flatten().map(|c| c.ty));
        let lparams = self.sort_level_params(&user_univs, &types);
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
                    ctors: ctors_of[vi].iter().map(|c| c.name).collect(),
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
        for (name, state) in &mut structures {
            for parent in &mut state.parents {
                if let Some(terms) = &mut parent.copied {
                    for term in terms {
                        let t = replace_inds(self, *term);
                        let t = self.m.mk_binding(true, &param_ids, t, false)?;
                        let t = self.m.mk_binding(true, &used, t, false)?;
                        *term = self.closed_type(t, parent.field)?;
                    }
                }
            }
            for (_, value) in state.defaults.iter_mut().chain(&mut state.inherited_defaults) {
                let v = self.m.instantiate_mvars(*value);
                let v = replace_inds(self, v);
                let v = self.m.mk_binding(true, &param_ids, v, false)?;
                let v = self.m.mk_binding(true, &used, v, false)?;
                let v = self.lambda_implicit(v, used.len() + param_ids.len());
                *value = self.closed_type(v, *name)?;
            }
            for (idx, _) in state.param_overrides.iter_mut().flat_map(|(_, ovs)| ovs) {
                *idx += used.len();
            }
        }
        for (vi, v) in views.iter().enumerate() {
            for (cidx, ctor) in ctors_of[vi].iter().enumerate() {
                let t = replace_inds(self, ctor.ty);
                // `withExplicitToImplicit`: the section variables and the parameters are implicit in constructors.
                let t = self.m.mk_binding(false, &param_ids, t, false)?;
                let t = self.explicit_to_implicit(t, param_ids.len());
                let t = self.update_forall_binder_infos(t, 0, &ctor.binders);
                let t = self.m.mk_binding(false, &used, t, false)?;
                let t = self.explicit_to_implicit(t, used.len());
                let t = self.closed_type(t, ctor.name)?;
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
                    name: ctor.name,
                    lparams: lparams.clone(),
                    ty: t,
                    kind: Kind::Ctor { induct: v.name, cidx: cidx as u32, nparams, nfields },
                    unsafe_,
                });
            }
        }
        Ok(InductiveBlock { constants: out, structures })
    }

    /// Lean's `typelessBinder?` + `elabParamInfoUpdates` (`MutualInductive.lean:430-468`):
    /// peels leading typeless bracketed binders that name header parameters (and not previously declared fields),
    /// returning the remaining binders and overrides indexed within the header parameters.
    fn elab_param_info_updates(
        &mut self,
        struct_params: &[Expr],
        binders: &[Syntax],
        field_ids: &[u32],
    ) -> R<(Vec<Syntax>, Vec<(usize, BI)>)> {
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
                let Some(idx) = struct_params.iter().position(|&p| self.m.fvar_id(p) == fid) else {
                    return err("Only parameters appearing in the declaration header may have their binders kinds be overridden\n\nHint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`");
                };
                if let Some(existing) = overrides.iter_mut().find(|(p, _)| *p == idx) {
                    existing.1 = bi;
                } else {
                    overrides.push((idx, bi));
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
    ) -> R<(Constructor, StructureState)> {
        let opt = if block.nargs() > 0 { block.arg(1) } else { Syntax::missing() };
        let fields: Vec<Syntax> = if block.nargs() > 0 { block.arg(2).arg(0).args().to_vec() } else { Vec::new() };
        let force_private = self.module_file && fields.iter().any(|f| f.arg(0).arg(2).has_atom("private"));
        let (id, private) = if opt.nargs() > 0 {
            let ctor = opt.arg(0);
            let mods = ctor.arg(0);
            if mods.args().iter().enumerate().any(|(i, m)| i != 0 && i != 2 && m.nargs() > 0) {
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
        // Field elaboration sees ordinary fields as locals and parents as constructor-valued lets.
        let mut members = StructureFields::default();
        members.state.class = class;
        let mut parents_with_locals = Vec::new();
        let mut defaults: Vec<(u32, Name, usize, Syntax)> = Vec::new();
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
                    let is_parent = members.parent_lets.contains(&id) || members.state.subobjects.iter().any(|&(p, _)| p == n);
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
                        members.state.auto_params.push((n, c));
                        continue;
                    }
                    return err(format!("field '{}' has already been declared in a parent structure", self.m.st_ref().names.display(n)));
                }
                let mut field_ids: Vec<u32> = members.stored.iter().map(|&x| self.m.fvar_id(x)).collect();
                field_ids.extend(members.replacements.iter().map(|&(id, _)| id));
                let (binders, overrides) = self.elab_param_info_updates(struct_params, &raw_binders, &field_ids)?;
                if !overrides.is_empty() {
                    members.state.param_overrides.push((n, overrides));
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
                    members.state.private_fields.push(n);
                }
                if protected {
                    members.state.protected_fields.push(n);
                }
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
                    members.state.auto_params.push((n, c));
                }
                members.stored.push(x);
            }
        }
        members.state.defaults = self.elab_field_defaults(&defaults, &members)?;
        let direct: Vec<_> = parents_with_locals.iter().map(|&(_, parent, _)| parent).collect();
        let order = self.structure_resolution_order(name, &direct);
        self.resolve_field_defaults(&mut members, &order[1..])?;
        let mut auto_params = Vec::new();
        for (index, &field) in members.stored.iter().enumerate() {
            let decl = self.m.fdecl(self.m.fvar_id(field));
            if let Some(&tactic) = members.state.resolved_tactics.get(&decl.name) {
                let level = self.m.get_level(decl.ty)?;
                auto_params.push((index, tactic, level));
            }
        }
        // mkCtorLCtx replaces each non-constructor field with its projection or parent value.
        let mut subst = rustc_hash::FxHashMap::default();
        for &(id, expr) in &members.replacements {
            let expr = self.m.instantiate_mvars(expr);
            let value = self.subst_structure_fields(expr, &subst);
            subst.insert(id, value);
        }
        for (field, structure, local) in parents_with_locals {
            let copied = if members.stored.contains(&local) {
                None
            } else {
                let decl = self.m.fdecl(self.m.fvar_id(local)).clone();
                Some([self.bind_ctor_fields(true, decl.ty, &members.stored, &subst),
                      self.bind_ctor_fields(true, local, &members.stored, &subst)])
            };
            members.state.parents.push(StructureParent { field, structure, copied });
        }
        let t = if members.ancestors.is_empty() {
            self.m.mk_forall(&members.stored, result)?
        } else {
            self.bind_ctor_fields(false, result, &members.stored, &subst)
        };
        let mut t = self.wrap_auto_params(t, 0, &auto_params);
        if !members.ancestors.is_empty() {
            // `mkCtor` puts the entire constructor type in field normal form once every parent is known.
            let ancestors: Vec<_> = members.ancestors.iter().map(|p| p.s).collect();
            t = self.reduce_field_projs(t, &ancestors);
            t = self.eta_struct_reduce(t, &ancestors)?;
        }
        let binders = opt.arg(0).arg(2);
        let (rest, overrides) = self.elab_param_info_updates(struct_params, binders.args(), &[])?;
        if !rest.is_empty() {
            return err("Expecting binders that update binder kinds of type parameters.");
        }
        members.state.field_context = self.m.lctx();
        for name in members.names.clone() {
            let field = self.structure_field_local(&members, name).expect("elaborated structure field");
            let ty = self.m.infer(field)?;
            members.state.fields.push((name, ty));
            let id = self.m.fvar_id(field);
            if members.parent_lets.contains(&id) || members.state.subobjects.iter().any(|&(f, _)| f == name) {
                members.state.parent_types.push(ty);
            }
        }
        self.m.set_lctx(lctx);
        Ok((Constructor { name: cname, ty: t, binders: overrides }, members.state))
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
            if members.parent_lets.contains(&self.m.fvar_id(x)) || members.state.subobjects.iter().any(|&(f, _)| f == name) {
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
                let &(id, _) = members.replacements.iter().find(|&&(id, _)| self.m.fdecl(id).name == name)?;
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
            let id = self.m.fvar_id(local);
            constructors.insert(id, self.m.fdecl(id).val.expect("constructor-valued parent"));
        }
        // A copied parent's constructor can refer to the locals of parents that came before it.
        // One pass replaces one edge of a parent dependency chain.
        for _ in 0..constructors.len() {
            let next = self.subst_structure_fields(e, &constructors);
            if next == e {
                break;
            }
            e = next;
        }
        let names: Vec<Name> = ancestors.iter().map(|a| a.s).collect();
        self.reduce_field_projs(e, &names)
    }

    /// Lean's relaxed structure resolution order. Direct parents constrain the merge before inherited orders.
    pub(super) fn structure_resolution_order(&self, s: Name, direct: &[Name]) -> Vec<Name> {
        let mut lists = vec![direct.to_vec()];
        for &parent in direct {
            let order = self.m.info().structures.get(&parent).map(|si| si.resolution_order.clone()).unwrap_or_default();
            lists.push(if order.is_empty() { vec![parent] } else { order });
        }
        let mut order = vec![s];
        lists.retain(|l| !l.is_empty());
        while !lists.is_empty() {
            let head = (1..=lists.len()).rev().find_map(|n| {
                let prefix = &lists[..n];
                prefix.iter().map(|l| l[0]).find(|&h| !prefix.iter().any(|l| l[1..].contains(&h)))
            }).expect("one list always has a consistent head");
            order.push(head);
            for l in &mut lists { l.retain(|&p| p != head); }
            lists.retain(|l| !l.is_empty());
        }
        order
    }

    /// Resolve value and tactic defaults together, before making either constructor. An explicit default
    /// overrides all inherited ones, then the first ancestor with an applicable default wins.
    fn resolve_field_defaults(&mut self, members: &mut StructureFields, order: &[Name]) -> R<()> {
        members.state.resolved_tactics.extend(members.state.auto_params.iter().copied());
        let (locals, fields, inherited) = self.default_fn_fields(members);
        let ancestors = &members.ancestors;
        for y in inherited {
            let f = self.m.fdecl(self.m.fvar_id(y)).name;
            if members.state.resolved_tactics.contains_key(&f) || members.state.defaults.iter().any(|&(n, _)| n == f) {
                continue;
            }
            for &s in order {
                let Some(parent) = ancestors.iter().find(|p| p.s == s) else { continue };
                if !self.flat_fields(s).contains(&f) {
                    continue;
                }
                if let Some(dfn) = self.field_default_fn(s, f, "_default")
                    && let Some(value) = self.instantiate_default_fn(dfn, &parent.us, &parent.args, &locals)?
                {
                    let value = self.parents_as_ctors(value, ancestors);
                    let typed: Vec<_> = fields.iter().map(|&x| {
                        let ty = self.m.fdecl(self.m.fvar_id(x)).ty;
                        (x, self.parents_as_ctors(ty, ancestors))
                    }).collect();
                    let value = self.default_fn_body(value, &typed)?;
                    members.state.inherited_defaults.push((f, value));
                    break;
                }
                if let Some(tactic) = self.field_default_fn(s, f, "_autoParam") {
                    members.state.resolved_tactics.insert(f, tactic);
                    break;
                }
            }
        }
        Ok(())
    }

    /// Lean's `getFnForFieldUsing?` for an ancestor's value or tactic default.
    fn field_default_fn(&mut self, s: Name, f: Name, suffix: &str) -> Option<Name> {
        let proj = self.m.info().structures.get(&s).and_then(|si| si.field(f)).map(|fi| fi.proj_fn);
        let base = match proj {
            Some(p) => p,
            None => self.m.st().names.append(s, f),
        };
        let dfn = self.m.st().names.str(base, suffix);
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
        let local = self.add_structure_parent(proj, t, bi, None, members)?;
        Ok((proj, pn, local))
    }

    /// Lean's `withStruct`: embed disjoint parents as subobjects. Construct a parent whose fields
    /// overlap existing ones by sharing those fields and copying only the remaining ones.
    fn add_structure_parent(&mut self, proj: Name, t: Expr, bi: BI, within: Option<Expr>, members: &mut StructureFields) -> R<Expr> {
        let t = self.m.whnf(t);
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
        let stored = within.is_none() && !elide && flat.iter().all(|f| !members.names.contains(f));
        // The field projections refer to the subobject before its local declaration exists.
        let receiver = if stored { Some(self.m.new_mvar(t, MKind::Natural)) } else { within };
        let Some((ctor, _, _)) = self.m.one_ctor_induct(s) else { return err("expected a structure constructor") };
        let ctor = self.m.st().cnst(ctor, &us);
        let ctor = self.m.st().apps(ctor, &args);
        let mut remaining = self.m.infer(ctor)?;
        let mut fields = Vec::new();
        let pos = members.ancestors.len();
        members.ancestors.push(Ancestor { s, us: us.clone(), args: args.to_vec(), local: None });
        for &name in &si.field_names {
            let f = si.field(name).expect("field of a structure");
            let E::Pi(_, _, ty, rest) = self.m.st_ref().get(remaining) else { return err("expected a constructor field") };
            let ty = self.m.consume_type_annotations(ty);
            let ancestors: Vec<Name> = members.ancestors.iter().map(|p| p.s).collect();
            let ty = self.reduce_field_projs(ty, &ancestors);
            let projection = receiver.map(|parent| {
                let pf = self.m.st().cnst(f.proj_fn, &us);
                let pf = self.m.st().apps(pf, &args);
                self.m.st().app(pf, parent)
            });
            let x = if f.subobject.is_some() {
                self.add_structure_parent(name, ty, f.bi, projection, members)?
            } else if let Some(x) = self.structure_field_local(members, name) {
                let prior = self.m.fdecl(self.m.fvar_id(x)).ty;
                if !self.m.is_def_eq(ty, prior)? {
                    return err(format!("field type mismatch for '{}'", self.m.st_ref().names.display(name)));
                }
                x
            } else {
                let x = self.m.push_local(name, ty, None, f.bi, false);
                members.names.push(name);
                if let Some(p) = projection {
                    members.replacements.push((self.m.fvar_id(x), p));
                } else {
                    if self.m.info().protected.contains(&f.proj_fn) { members.state.protected_fields.push(name); }
                    members.stored.push(x);
                }
                x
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
            let projection = receiver.map(|r| self.m.st().app(pf, r));
            self.add_structure_parent(f, ty, BI::Default, projection, members)?;
        }
        let local = self.m.push_local(proj, t, Some(value), bi, false);
        let id = self.m.fvar_id(local);
        if stored {
            let slot = self.mvar_id(receiver.expect("the stored parent"));
            self.m.assign(slot, local);
            members.stored.push(local);
            members.state.subobjects.push((proj, s));
        } else {
            members.replacements.push((id, value));
            members.parent_lets.push(id);
        }
        members.names.push(proj);
        members.ancestors[pos].local = Some(local);
        Ok(local)
    }

    /// Lean's `withStruct` shares a parent already reached through another inheritance path.
    fn existing_structure_parent(&mut self, proj: Name, s: Name, t: Expr, members: &StructureFields) -> R<Option<Expr>> {
        if let Some(x) = self.structure_field_local(members, proj) {
            let id = self.m.fvar_id(x);
            let parent = members.parent_lets.contains(&id) || members.state.subobjects.iter().any(|&(f, _)| f == proj);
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

    fn subst_structure_fields(&mut self, e: Expr, subst: &rustc_hash::FxHashMap<u32, Expr>) -> Expr {
        self.m.st().replace(e, &mut |st, x, _| match st.get(x) {
            E::FVar(id) => subst.get(&id).copied(),
            _ if !st.has_fvar(x) => Some(x),
            _ => None,
        })
    }

    /// In the constructor telescope each stored subobject is an ordinary binder, and fields
    /// reached through it are projections. Default values use the field locals themselves.
    fn bind_ctor_fields(&mut self, lambda: bool, body: Expr, stored: &[Expr], subst: &rustc_hash::FxHashMap<u32, Expr>) -> Expr {
        let body = self.m.instantiate_mvars(body);
        let mut body = self.subst_structure_fields(body, subst);
        for &x in stored.iter().rev() {
            let id = self.m.fvar_id(x);
            let d = self.m.fdecl(id);
            let (n, bi, ty) = (d.name, d.bi, d.ty);
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.subst_structure_fields(ty, subst);
            let b = self.m.st().abstract_fvars(body, &[id]);
            body = if lambda { self.m.st().lam(n, bi, ty, b) } else { self.m.st().pi(n, bi, ty, b) };
        }
        body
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
        while names.len() < n {
            match self.m.st_ref().get(it) {
                E::Pi(x, _, _, b) => { names.push(x); it = b; }
                E::MData(_, b) => it = b,
                _ => break,
            }
        }
        Ok(self.rename_arrow_binders(r, &names[..n.min(names.len())]))
    }

    fn rename_arrow_binders(&mut self, t: Expr, names: &[Name]) -> Expr {
        let Some((&n, rest)) = names.split_first() else { return t };
        let E::Pi(old, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let n = if self.m.st_ref().names.has_macro_scopes(old) { n } else { old };
        let b = self.rename_arrow_binders(b, rest);
        self.m.st().pi(n, bi, d, b)
    }

    /// The common prefix of indices that can become parameters of this mutual block
    /// (`fixedIndicesToParams`). Header and constructor types are already applied to the
    /// shared parameters. Every recursive occurrence must preserve each promoted index.
    fn fixed_indices_to_params(
        &mut self, nparams: usize, headers: &[Expr], nindices: &[u32], inds: &[Expr],
        ctors: &[Vec<Constructor>],
    ) -> R<usize> {
        let mut prefix = nindices.iter().copied().min().unwrap_or(0) as usize;
        if prefix == 0 || !self.m.opts().inductive_auto_promote_indices {
            return Ok(0);
        }
        let saved = self.m.lctx();
        for ctor in ctors.iter().flatten() {
            let (fields, result) = self.m.forall_telescope_reducing(ctor.ty);
            let (_, args) = self.m.st_ref().app_args(result);
            let indices = &args[nparams..];
            prefix = fields.iter().zip(indices).take(prefix).take_while(|(x, i)| x == i).count();
            let mut seen = rustc_hash::FxHashSet::default();
            let mut todo: Vec<_> = fields.iter().map(|&x| self.m.fdecl(self.m.fvar_id(x)).ty).collect();
            while prefix > 0 && let Some(e) = todo.pop() {
                if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
                    continue;
                }
                let st = self.m.st_ref();
                if inds.contains(&st.app_fn(e)) {
                    let (_, args) = st.app_args(e);
                    prefix = args.iter().skip(nparams).zip(indices).take(prefix).take_while(|(a, i)| a == i).count();
                    continue;
                }
                match st.get(e) {
                    E::App(f, a) | E::Pi(_, _, f, a) | E::Lam(_, _, f, a) => todo.extend([f, a]),
                    E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                    E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                    _ => {}
                }
            }
            self.m.set_lctx(saved);
            if prefix == 0 { return Ok(0); }
        }

        // Test domains of all other headers followed by all constructors in declaration
        // order. Unification here may assign universe metavariables, as in Eq.refl.
        let mut others: Vec<_> = headers[1..].iter().copied()
            .chain(ctors.iter().flatten().map(|c| c.ty))
            .map(|t| self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t)))
            .collect();
        let mut first = headers[0];
        let result = (|| {
            for i in 0..prefix {
                let E::Pi(_, _, dom, body) = self.m.st_ref().get(first) else { return Ok(i) };
                for &other in &others {
                    let E::Pi(_, _, other_dom, _) = self.m.st_ref().get(other) else { return Ok(i) };
                    if !self.m.is_def_eq(other_dom, dom)? { return Ok(i); }
                }
                let name = self.m.n("a");
                let param = self.m.push_local(name, dom, None, BI::Default, false);
                first = self.m.st().instantiate1(body, param);
                for other in &mut others {
                    let E::Pi(_, _, _, body) = self.m.st_ref().get(*other) else { unreachable!() };
                    let body = self.m.st().instantiate1(body, param);
                    *other = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(body));
                }
            }
            Ok(prefix)
        })();
        self.m.set_lctx(saved);
        result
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
    pub(super) fn mk_projections(&mut self, s: Name, state: &StructureState, exported: crate::modules::Exported) -> R<Vec<Name>> {
        let class = state.class;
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
            let name = if state.private_fields.contains(&f) { self.mk_private_name(name) } else { name };
            let ty = self.m.mk_forall(&args, d)?;
            let ty = self.with_binder_infos(ty, &bis);
            let ty = self.infer_implicit(ty, np);
            let ty = if let Some((_, ovs)) = state.param_overrides.iter().find(|(fname, _)| *fname == f) {
                self.update_forall_binder_infos(ty, 0, ovs)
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
            let tags: &[&str] = match (!is_prop && !class, state.protected_fields.contains(&f)) {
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
    pub(super) fn mk_flat_ctor(&mut self, s: Name, state: &StructureState, ancestors: &[Name]) -> R<Const> {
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
            let v = match state.subobjects.iter().find(|&&(proj, _)| proj == x) {
                Some(&(_, p)) => self.flat_parent_fields(p, d, &mut fields, &state.resolved_tactics)?,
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
    fn flat_parent_fields(&mut self, p: Name, ty: Expr, fields: &mut Vec<Expr>, tactics: &rustc_hash::FxHashMap<Name, Name>) -> R<Expr> {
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
            let d = self.m.consume_type_annotations(d);
            let d = if let Some(&tactic) = tactics.get(&x) {
                let u = self.m.get_level(d)?;
                let ap = self.cnst_named("autoParam", &[u]);
                let tac = self.m.st().cnst(tactic, &[]);
                self.m.st().apps(ap, &[d, tac])
            } else { d };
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
