//! Lean's `instance` command and `instance` attribute in a file build: the name `mkInstanceName` gives a nameless
//! instance, the `instance_reducible` default of `elabMutualDef`, and `addInstance`'s entry (its discrimination tree
//! keys, priority and synthesis order) as the elaboration-data record stock writes (`TermElab.lean meta`), which
//! importers' instance search reads.
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::name::{Name, Part};
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// An attribute's kind (Lean's `AttributeKind`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrKind {
    Global,
    Local,
    Scoped,
}

impl AttrKind {
    /// The kind `Term.attrKind` syntax gives.
    pub(super) fn of(stx: &Syntax) -> AttrKind {
        if stx.has_atom("local") {
            AttrKind::Local
        } else if stx.has_atom("scoped") {
            AttrKind::Scoped
        } else {
            AttrKind::Global
        }
    }
}

/// The winnowed expressions already printed and the constants contributing to the name.
/// Winnowing interns terms with canonical binders, so one expression index suffices as a key.
#[derive(Default)]
struct NameState {
    seen: FxHashSet<Expr>,
    consts: Vec<Name>,
}

/// Lean's `String.capitalize` and `decapitalize`: the first character's ASCII case changed.
fn recase(s: &str, upper: bool) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => (if upper { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() }).to_string() + cs.as_str(),
        None => String::new(),
    }
}

impl NameState {
    fn visit(&mut self, store: &crate::env::Store, e: Expr, omit_top_forall: bool, out: &mut String) {
        if !self.seen.insert(e) {
            return;
        }
        match store.get(e) {
            E::Const(n, _) => {
                self.consts.push(n);
                if let Some(part) = store.names.last_str(store.names.erase_macro_scopes(n)) {
                    out.push_str(&recase(part, true));
                }
            }
            E::App(f, x) => {
                self.visit(store, f, false, out);
                self.visit(store, x, false, out);
            }
            E::Pi(_, _, ty, body) => {
                let at = out.len();
                out.push_str("Forall");
                self.visit(store, ty, false, out);
                let omit = omit_top_forall && out.len() == at + "Forall".len();
                if omit {
                    out.truncate(at);
                }
                self.visit(store, body, omit, out);
            }
            E::Sort(l) => out.push_str(match store.lv.get(l) {
                crate::level::LNode::Zero => "Prop",
                crate::level::LNode::Succ(_) => "Type",
                _ => "Sort",
            }),
            _ => {}
        }
    }
    /// `mkBaseNameAux`: the top-level foralls named with `Of`, after the body.
    fn base(&mut self, store: &crate::env::Store, mut e: Expr) -> String {
        let mut binders = Vec::new();
        while let E::Pi(_, _, ty, body) = store.get(e) {
            binders.push(ty);
            e = body;
        }
        let mut out = String::new();
        self.visit(store, e, false, &mut out);
        let mut suffixes = Vec::new();
        for ty in binders.into_iter().rev() {
            let mut suffix = String::new();
            self.visit(store, ty, true, &mut suffix);
            if !suffix.is_empty() {
                suffixes.push(suffix);
            }
        }
        for suffix in suffixes.into_iter().rev() {
            out.push_str("Of");
            out.push_str(&suffix);
        }
        out
    }
}

/// Lean's `Expr.etaExpandedStrict?`: `f` when `e` is `fun x₁ … xₙ => f x₁ … xₙ` with `n ≥ 1` and `f` not mentioning
/// the `xᵢ`.
pub(super) fn eta_expanded_strict(st: &crate::env::Store, e: Expr) -> Option<Expr> {
    let mut n = 0;
    let mut b = e;
    while let E::Lam(_, _, _, body) = st.get(b) {
        b = body;
        n += 1;
    }
    if n == 0 {
        return None;
    }
    for i in 0..n {
        match st.get(b) {
            E::App(f, a) if st.get(a) == E::BVar(i) => b = f,
            _ => return None,
        }
    }
    (st.ex.lbr(b) == 0).then_some(b)
}

impl<C: Core> Elab<C> {
    /// Lean's `mkDefViewOfInstance`'s declaration identifier: the `instance` declaration `c` as it is when named,
    /// otherwise with the identifier `mkInstanceName` gives it.
    pub(super) fn instance_decl(&mut self, c: &Syntax) -> R<Syntax> {
        let d = c.arg(1);
        let declared = d.arg(3);
        let tracing = self.m.opts().trace_instance_name;
        if declared.nargs() > 0 && !tracing { return Ok(c.clone()); }
        let sig = d.arg(4);
        // The previous declaration's name is hidden until the next one sets its own.
        self.m.set_hidden(&[]);
        let name = self.without_modifying_quot(|me| me.mk_instance_name(sig.arg(0).args(), &sig.arg(1).arg(1)))?;
        if tracing {
            let full = self.m.st().names.append(self.scope.ns, name);
            let input = Syntax::node(self.k.null, vec![d.arg(1), Syntax::ident(full), declared.clone()]);
            self.lean_builtin_command("Leap.traceInstanceName", "instance name", false, &input.to_stx())?;
        }
        if declared.nargs() > 0 { return Ok(c.clone()); }
        let (null, decl_id) = (self.k.null, self.m.n("Lean.Parser.Command.declId"));
        let mut ident = Syntax::ident(name);
        if let crate::syntax::Info::Synth { pos, end, .. } = d.arg(1).synth_info() {
            ident.1 = crate::syntax::Info::Synth { pos, end, canonical: true };
        }
        let id = Syntax::node(null, vec![Syntax::node(decl_id, vec![ident, Syntax::node(null, Vec::new())])]);
        let mut args = d.args().to_vec();
        args[3] = id;
        let mut cargs = c.args().to_vec();
        cargs[1] = Syntax::with_info(crate::syntax::Node::Node(d.kind(), args), d.1);
        Ok(Syntax::with_info(crate::syntax::Node::Node(c.kind(), cargs), c.1))
    }

    /// Lean's `expandWhereStructInst`: the body `where f₁ := v₁; …` of a declaration as the structure instance
    /// `{ f₁ := v₁, … }`, with trailing helper declarations expanded as `let rec`.
    pub(super) fn expand_where_struct_inst(&mut self, val: &Syntax) -> R<Syntax> {
        let null = self.k.null;
        let args = vec![
            Syntax::atom("{"),
            Syntax::node(null, Vec::new()),
            val.arg(1),
            Syntax::node(self.k.opt_ellipsis, vec![Syntax::node(null, Vec::new())]),
            Syntax::node(null, Vec::new()),
            Syntax::atom("}"),
        ];
        let body = Syntax::node(self.k.struct_inst, args);
        Ok(if val.arg(2).nargs() > 0 {
            self.expand_where_decls(&val.arg(2).arg(0), body)
        } else {
            body
        })
    }

    /// Lean's `mkInstanceName`: the binders and type elaborated on their own (with the section variables, as
    /// `runTermElabM` has them), named by `mkBaseNameWithSuffix "inst"`, and made unused in the current namespace
    /// (`mkUnusedBaseName`). The elaboration leaves nothing behind (`set savedState`), auxiliary declarations
    /// included.
    fn mk_instance_name(&mut self, binders: &[Syntax], ty: &Syntax) -> R<Name> {
        // `runTermElabM`: a fresh elaboration, nothing of the command before it cached (its own names were hidden).
        self.reset();
        self.m.set_scope(&self.scope.active, &self.scope.local_instances, &self.scope.erased_instances);
        let saved = self.save_elab();
        let info = std::mem::take(&mut self.info);
        self.info.enabled = info.enabled;
        let aux_gen = (self.aux_name_base, self.aux_name_idx, self.command_aux_name_idx, std::mem::take(&mut self.aux_name_parents));
        let saved_errors = std::mem::take(&mut self.errors);
        let lctx = self.m.lctx();
        let univs = std::mem::replace(&mut self.level_names, self.scope.univs.clone());
        let vars = self.scope.vars.clone();
        // `runTermElabM`'s `sectionFVars`: the variables' unique names stand for these locals.
        let section_fvars = std::mem::take(&mut self.section_fvars);
        let name: R<Name> = (|| {
            // Auto-implicit binder types may depend on the section variables in scope at the restart.
            let (locals, autos) = self.elab_section_vars(&vars)?;
            let locals = self.add_auto_bound(autos, locals, &mut [])?;
            let declared = &locals[locals.len() - vars.len()..];
            self.section_fvars.extend(vars.iter().map(|v| v.uid).zip(declared.iter().copied()));
            let (name, _) = self.with_auto_bound(|me| {
                let xs = me.elab_binders(binders)?;
                let recover = std::mem::replace(&mut me.err_to_sorry, false);
                let t = me.elab_type(ty);
                me.err_to_sorry = recover;
                let t = t?;
                let t = me.m.instantiate_mvars(t);
                let t = me.m.mk_forall(&xs, t)?;
                me.base_name_with_suffix("inst", t)
            })?;
            Ok(name)
        })();
        let name = match name {
            Ok(n) => n,
            Err(_) => {
                let inst = self.m.n("inst");
                let k = self.fresh_macro_scope();
                self.add_scope(inst, k)
            }
        };
        let result = self.unused_base_name(name);
        self.restore_elab(&saved);
        self.m.set_lctx(lctx);
        self.level_names = univs;
        self.section_fvars = section_fvars;
        self.info = info;
        self.errors = saved_errors;
        (self.aux_name_base, self.aux_name_idx, self.command_aux_name_idx, self.aux_name_parents) = aux_gen;
        result
    }

    /// `mkUnusedBaseName`: `name`, or `name_i` for the first `i` from 1 on, whichever the current namespace does not
    /// have yet, in its private or its public form (`Macro.hasDecl`).
    pub(super) fn unused_base_name(&mut self, name: Name) -> R<Name> {
        let ns = self.scope.ns;
        let taken = |me: &mut Self, n: Name| {
            let full = me.m.st().names.append_scoped(ns, n);
            let private = me.mk_private_name(full);
            let public = me.private_to_user(full);
            let exporting = me.replace_exporting(false);
            let used = me.m.find(private).is_some() || me.m.find(public).is_some();
            me.set_exporting(exporting);
            used
        };
        if !taken(self, name) {
            return Ok(name);
        }
        for i in 1.. {
            let n = self.m.st().names.append_after(name, &format!("_{i}"));
            if !taken(self, n) {
                return Ok(n);
            }
        }
        unreachable!()
    }

    /// `mkBaseNameWithSuffix pre type`: the winnowed type named, with the project's module suffix when the name
    /// mentions nothing of the current module or project.
    pub(super) fn base_name_with_suffix(&mut self, pre: &str, ty: Expr) -> R<Name> {
        let original_type = ty;
        let ty = self.m.instantiate_mvars(ty);
        let mut st = NameState::default();
        // `visitNamespace`: each prefix of the namespace that is a constant counts as seen.
        let mut ns = self.scope.ns;
        while !ns.is_anon() {
            if matches!(self.m.st_ref().names.part(ns), Part::Str(_)) && self.m.find(ns).is_some() {
                st.seen.insert(self.m.st().cnst(ns, &[]));
                st.consts.push(ns);
            }
            ns = self.m.st_ref().names.prefix(ns);
        }
        let mut cache = rustc_hash::FxHashMap::default();
        let w = self.winnow(ty, &mut cache)?;
        let body = st.base(self.m.st_ref(), w);
        let name = format!("{pre}{body}");
        let project = self.m.st_ref().names.root(self.module);
        let project_local = st.consts.iter().any(|&c| self.m.module_of(c).is_none_or(|m| self.m.st_ref().names.root(m) == project));
        let name = if project_local {
            name
        } else {
            let mut suffix = String::new();
            let names = &self.m.st_ref().names;
            for p in names.parts(project) {
                if let Part::Str(s) = p {
                    suffix.push('_');
                    suffix.push_str(&recase(names.sym_str(s), false));
                }
            }
            name + &suffix
        };
        let name = self.m.st().names.str(Name::ANON, &name);
        Ok(if self.has_hygienic_const(original_type) {
            let scope = self.fresh_macro_scope();
            self.add_scope(name, scope)
        } else {
            name
        })
    }

    /// Whether `e` mentions a constant whose name has macro scopes.
    fn has_hygienic_const(&mut self, e: Expr) -> bool {
        let mut todo = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) if self.m.st_ref().names.has_macro_scopes(c) => return true,
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        false
    }

    /// `getParentProjArg`: the structure `e` projects to a parent of, when `e` is a parent projection applied to
    /// its parameters and one structure.
    fn parent_proj_arg(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return None };
        let part @ Part::Str(_) = self.m.st_ref().names.part(c) else { return None };
        let info = *self.m.info().projections.get(&c)?;
        if args.len() != info.nparams as usize + 1 {
            return None;
        }
        let crate::env::Kind::Ctor { induct, .. } = self.m.find(info.ctor)?.kind else { return None };
        let field = self.m.st().names.mk(Name::ANON, part);
        self.m.info().structures.get(&induct)?.field(field)?.subobject?;
        args.last().copied()
    }

    /// `isTypeFormer`: whether `e`'s type is a sort after its binders.
    fn is_type_former(&mut self, e: Expr) -> R<bool> {
        let mut ty = self.m.infer(e)?;
        let mut result = ty;
        while let E::Pi(_, _, _, body) = self.m.st_ref().get(result) {
            result = body;
        }
        if matches!(self.m.st_ref().get(result), E::Sort(_)) { return Ok(true); }

        // Only open the telescope when reducing a dependent result actually needs its locals.
        let saved = self.m.lctx();
        let mut locals = Vec::new();
        let is_former = loop {
            while let E::Pi(name, bi, domain, body) = self.m.st_ref().get(ty) {
                let domain = self.m.st().instantiate_rev(domain, &locals);
                locals.push(self.m.push_local_raw(name, domain, None, bi));
                ty = body;
            }
            ty = self.m.st().instantiate_rev(ty, &locals);
            locals.clear();
            ty = self.whnf_d(ty);
            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                break matches!(self.m.st_ref().get(ty), E::Sort(_));
            }
        };
        self.m.set_lctx(saved);
        Ok(is_former)
    }

    /// `winnowExpr`: the parts of `e` that name it, proofs and implicit arguments other than types left out.
    fn winnow(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&w) = cache.get(&e) {
            return Ok(w);
        }
        let w = self.winnow_core(e, cache)?;
        cache.insert(e, w);
        Ok(w)
    }

    fn winnow_core(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if self.m.is_proof(e) {
            return Ok(self.m.st().bvar(0));
        }
        Ok(match self.m.st_ref().get(e) {
            E::App(..) => {
                if let Some(x) = self.parent_proj_arg(e) {
                    return self.winnow(x, cache);
                }
                let (f, args) = self.m.st_ref().app_args(e);
                // The explicit arguments, and the type and type family arguments.
                let mut fty = self.m.infer(f)?;
                let mut j = 0;
                let mut w = self.winnow(f, cache)?;
                for i in 0..args.len() {
                    if !matches!(self.m.st_ref().get(fty), E::Pi(..)) {
                        let t = self.m.st().instantiate_rev(fty, &args[j..i]);
                        fty = self.m.with_transparency(crate::meta::Transparency::All, |m| m.whnf(t));
                        j = i;
                    }
                    let E::Pi(_, bi, _, body) = self.m.st_ref().get(fty) else { return err("instance name: a function type expected") };
                    fty = body;
                    let arg = args[i];
                    let is_sort = matches!(self.m.st_ref().get(arg), E::Sort(_));
                    if (bi == BI::Default || (!is_sort && self.is_type_former(arg)?)) && !self.m.is_proof(arg) {
                        let a = self.winnow(arg, cache)?;
                        w = self.m.st().app(w, a);
                    }
                }
                w
            }
            E::Pi(n, bi, ty, body) => {
                let saved = self.m.lctx();
                let x = self.m.push_local(n, ty, None, bi, false);
                let result = (|| {
                    let ty_w = if self.m.st_ref().ex.lbr(body) > 0 { self.m.st().bvar(0) } else { self.winnow(ty, cache)? };
                    let b = self.m.st().instantiate1(body, x);
                    let body_w = self.winnow(b, cache)?;
                    Ok(self.m.st().pi(Name::ANON, BI::Default, ty_w, body_w))
                })();
                self.m.set_lctx(saved);
                return result;
            }
            E::Lam(n, bi, ty, body) => {
                if let Some(f) = eta_expanded_strict(self.m.st_ref(), e) {
                    return self.winnow(f, cache);
                }
                let saved = self.m.lctx();
                let x = self.m.push_local(n, ty, None, bi, false);
                let b = self.m.st().instantiate1(body, x);
                let result = self.winnow(b, cache);
                self.m.set_lctx(saved);
                return result;
            }
            E::Let(_, _, v, b, _) => {
                let b = self.m.st().instantiate1(b, v);
                self.winnow(b, cache)?
            }
            E::Sort(l) => {
                use crate::level::{LevelStore, LNode};
                let l = match self.m.st_ref().lv.get(l) {
                    LNode::Zero => LevelStore::ZERO,
                    LNode::Succ(_) => self.m.st().lv.succ(LevelStore::ZERO),
                    _ => {
                        let u = self.m.n("u");
                        self.m.st().lv.param(u)
                    }
                };
                self.m.st().sort(l)
            }
            E::Const(c, _) => self.m.st().cnst(c, &[]),
            E::MData(_, x) => self.winnow(x, cache)?,
            _ => self.m.st().bvar(0),
        })
    }

    /// Lean's instance declaration after `addDecl` (hook in `file_declaration`): `elabMutualDef`'s default of
    /// `@[instance_reducible]` for an instance of a type that is no proposition without a reducibility attribute,
    /// then the `instance` attribute of `mkDefViewOfInstance`, with the declaration's attribute kind and priority.
    pub(super) fn instance_command(&mut self, c: &Syntax, name: Name) -> R<()> {
        let d = c.arg(1);
        let attrs: Vec<String> = c.arg(0).arg(1).args().iter().flat_map(|a| a.arg(1).args().to_vec()).map(|a| a.arg(1).head_token(&self.m.st().names)).collect();
        let reducibility = attrs.iter().any(|a| matches!(a.as_str(), "reducible" | "instance_reducible" | "implicit_reducible" | "irreducible"));
        let ty = self.m.find(name).map(|c| c.ty).ok_or_else(|| crate::meta::Ex::Error(format!("unknown constant {}", self.m.st_ref().names.display(name)).into()))?;
        if !reducibility && !self.m.is_prop(ty) {
            // In force for the declaration's attributes, which come after.
            let rec = crate::record::Record::Reducibility { name, status: "instanceReducible".into(), scope: None };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        let prio = if d.arg(2).nargs() > 0 { self.priority(&d.arg(2).arg(0).arg(3))? } else { 1000 };
        self.add_instance(name, AttrKind::of(&d.arg(0)), prio)
    }

    pub(super) fn set_instance_reducible(&mut self, name: Name) {
        if self.m.info().red(name) != crate::info::Red::InstanceReducible {
            let rec = crate::record::Record::Reducibility { name, status: "instanceReducible".into(), scope: None };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
    }

    /// Lean.Meta.registerInstance sets the transparency before validating and registering the instance.
    pub(super) fn register_instance(&mut self, name: Name, kind: AttrKind, priority: u32) -> R<()> {
        self.set_instance_reducible(name);
        self.add_instance(name, kind, priority)
    }

    /// The `instance` attribute `inst` (an `attrInstance`) on the constant `decl` (hook in `apply_attr`).
    pub(super) fn instance_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let attr = inst.arg(1);
        let prio = if attr.arg(1).nargs() > 0 { self.priority(&attr.arg(1).arg(0))? } else { 1000 };
        self.add_instance(decl, AttrKind::of(&inst.arg(0)), prio)
    }

    /// The `default_instance` attribute `inst` on the constant `decl` (Lean's `addDefaultInstance`): the record of
    /// the class `decl` is an instance of, with the attribute's priority.
    pub(super) fn default_instance_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let attr = inst.arg(1);
        let prio = if attr.arg(1).nargs() > 0 { self.priority(&attr.arg(1).arg(0))? } else { 1000 };
        let (_, class) = self.instance_keys(decl)?;
        let rec = crate::record::Record::DefaultInstance { name: decl, class, priority: prio };
        self.new_entries.push(rec);
        Ok(())
    }

    /// Lean's `addInstance`: a local instance in the scope, or the instance record (`instanceExtension`'s entry),
    /// global or scoped to the current namespace.
    fn add_instance(&mut self, decl: Name, kind: AttrKind, prio: u32) -> R<()> {
        if kind == AttrKind::Local {
            self.scope.local_instances.push((decl, prio));
            return Ok(());
        }
        let mut rec = self.instance_record(decl, prio)?;
        if kind == AttrKind::Scoped && let crate::record::Record::Instance { scope, .. } = &mut rec {
            *scope = Some(self.scope.ns);
        }
        self.new_entries.push(rec);
        Ok(())
    }

    /// The record of `decl` as a global instance of priority `prio`.
    pub(super) fn instance_record(&mut self, decl: Name, prio: u32) -> R<crate::record::Record> {
        let (keys, class) = self.instance_keys(decl)?;
        let synth_order = self.synth_order(decl)?;
        Ok(crate::record::Record::Instance { name: decl, class: Some(class), priority: prio, synth_order, scope: None, keys })
    }

    /// `mkInstanceKey`: the discrimination tree keys of `decl`'s type after its binders, as stock writes them,
    /// and its class.
    fn instance_keys(&mut self, decl: Name) -> R<(Vec<String>, Name)> {
        let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| crate::meta::Ex::Error("unknown instance".into()))?;
        let s = self.m.save();
        self.m.enter_depth();
        let r = (|| {
            let (_, _, t) = self.meta_telescope_reducing(ty);
            let class = self.m.is_class(t).ok_or_else(|| crate::meta::Ex::Error(format!("instance {} of no class", self.m.st_ref().names.display(decl)).into()))?;
            let keys = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.dt_path(t))?;
            let keys = keys.iter().map(|&k| self.key_string(k)).collect::<R<Vec<_>>>()?;
            Ok((keys, class))
        })();
        self.m.exit_depth();
        self.m.restore(s);
        r
    }

    /// `forallMetaTelescopeReducing`: `t`'s binders as fresh metavariables, with their binder kinds, and the rest.
    pub(super) fn meta_telescope_reducing(&mut self, t: Expr) -> (Vec<Expr>, Vec<BI>, Expr) {
        let (mut xs, mut bis, mut t) = (Vec::new(), Vec::new(), t);
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                t = self.m.whnf(t);
            }
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { break };
            let x = self.m.new_mvar(d, crate::meta::MKind::Natural);
            xs.push(x);
            bis.push(bi);
            t = self.m.st().instantiate1(b, x);
        }
        (xs, bis, t)
    }

    /// A discrimination tree key as `TermElab.lean`'s `keyToString` writes it.
    pub(super) fn key_string(&self, k: crate::meta::discr::Key) -> R<String> {
        use crate::meta::discr::Key;
        let names = &self.m.st_ref().names;
        let name = |n: Name| crate::pretty::names::to_string(names, n);
        Ok(match k {
            Key::Const(n, a) => format!("const:{}:{a}", name(n)),
            Key::FVar(..) => "fvar".into(),
            Key::Lit(v) => format!("lit:{v}"),
            Key::BigLit(i) => match self.m.info().big_lits.iter().find(|(_, j)| **j == i) {
                Some((v, _)) => format!("lit:{v}"),
                None => return err("a key's literal is not in the literal table"),
            },
            Key::Str(n) => format!("lit:{}", super::core_macros::quote_str(names.last_str(n).expect("literal string component"))),
            Key::Star => "*".into(),
            Key::Other => "other".into(),
            Key::Arrow => "arrow".into(),
            Key::Proj(n, i, a) => format!("proj:{}:{i}:{a}", name(n)),
        })
    }

    /// The out- and semi-out-parameter positions of the class application `t` (`getSemiOutParamPositionsOf`).
    fn semi_out_params(&mut self, t: Expr) -> R<Vec<usize>> {
        let f = self.m.st_ref().app_fn(t);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return Ok(Vec::new()) };
        let mut pos: Vec<usize> = self.m.info().classes.get(&c).map(|ci| ci.out_params.iter().map(|&i| i as usize).collect()).unwrap_or_default();
        let fty = self.m.infer(f)?;
        let lctx = self.m.lctx();
        let (args, _) = self.m.forall_telescope_reducing(fty);
        let semi = self.m.k().semi_out_param;
        for (i, &a) in args.iter().enumerate() {
            let at = self.m.infer(a)?;
            if self.m.st_ref().head_const(at) == Some(semi) {
                pos.push(i);
            }
        }
        self.m.set_lctx(lctx);
        Ok(pos)
    }

    /// Lean's `computeSynthOrder`: the instance arguments in an order in which each one's non-out-parameters are
    /// known when it is synthesized, left to right otherwise.
    fn synth_order(&mut self, decl: Name) -> R<Vec<u32>> {
        let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| crate::meta::Ex::Error("unknown instance".into()))?;
        let proj = self.m.info().projections.get(&decl).map(|p| p.nparams as usize);
        let s = self.m.save();
        let lctx = self.m.lctx();
        self.m.enter_depth();
        let r = self.synth_order_core(ty, proj);
        self.m.exit_depth();
        self.m.set_lctx(lctx);
        self.m.restore(s);
        r
    }

    fn synth_order_core(&mut self, ty: Expr, proj: Option<usize>) -> R<Vec<u32>> {
        let saved = self.m.transparency();
        self.m.set_transparency(crate::meta::Transparency::Reducible);
        let r = (|| {
            let (mvars, bis, t) = self.meta_telescope_reducing(ty);
            let t = self.m.whnf(t);
            let (vars, _) = self.m.forall_telescope_reducing(ty);
            let ids: Vec<u32> = mvars.iter().map(|&x| match self.m.st_ref().get(x) {
                E::MVar(m) => m,
                _ => unreachable!("a fresh metavariable"),
            }).collect();
            let outs = self.semi_out_params(t)?;
            let (_, targs) = self.m.st_ref().app_args(t);
            for (i, &a) in targs.iter().enumerate() {
                if !outs.contains(&i) {
                    self.assign_mvars_in(a, &ids, &vars)?;
                }
            }
            let mut synthed = Vec::new();
            let mut to_synth: Vec<usize> = (0..mvars.len()).filter(|&i| bis[i] == BI::Inst).collect();
            while !to_synth.is_empty() {
                let mut next = None;
                for &i in &to_synth {
                    let at = self.m.infer(mvars[i])?;
                    let at = self.m.instantiate_mvars(at);
                    if proj == Some(i) {
                        self.assign_mvars_in(at, &ids, &vars)?;
                        next = Some(i);
                        break;
                    }
                    let lctx = self.m.lctx();
                    let (_, b) = self.m.forall_telescope_reducing(at);
                    let b = self.m.whnf(b);
                    let outs = self.semi_out_params(b)?;
                    let (_, bargs) = self.m.st_ref().app_args(b);
                    let ready = bargs.iter().enumerate().all(|(j, &a)| outs.contains(&j) || !self.m.st_ref().has_mvar(a));
                    self.m.set_lctx(lctx);
                    if ready {
                        next = Some(i);
                        break;
                    }
                }
                let next = next.unwrap_or(to_synth[0]);
                synthed.push(next as u32);
                to_synth.retain(|&i| i != next);
                let nt = self.m.infer(mvars[next])?;
                self.assign_mvars_in(nt, &ids, &vars)?;
                self.assign_mvars_in(mvars[next], &ids, &vars)?;
            }
            Ok(synthed)
        })();
        self.m.set_transparency(saved);
        r
    }

    /// `assignMVarsIn`: each of the telescope's metavariables in `e` (and in their types) assigned its free
    /// variable.
    fn assign_mvars_in(&mut self, e: Expr, ids: &[u32], vars: &[Expr]) -> R<()> {
        for m in self.m.collect_mvars(e) {
            if let Some(i) = ids.iter().position(|&x| x == m) {
                self.m.assign(m, vars[i]);
            }
            let t = self.m.mdecl(m).ty;
            self.assign_mvars_in(t, ids, vars)?;
        }
        Ok(())
    }
}
