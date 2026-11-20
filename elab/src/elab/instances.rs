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
use std::rc::Rc;

/// An attribute's kind (Lean's `AttributeKind`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrKind {
    Global,
    Local,
    Scoped,
}

impl AttrKind {
    pub(super) fn require_global(self, attr: &str) -> R<()> {
        let scope = match self {
            Self::Global => return Ok(()),
            Self::Local => "local",
            Self::Scoped => "scoped",
        };
        err(format!("Invalid attribute scope: Attribute `[{attr}]` must be global, not `{scope}`"))
    }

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

/// A term as `winnowExpr` leaves it for naming: compared up to binder names and kinds, as Lean's `ExprSet` does.
#[derive(Clone, PartialEq, Eq, Hash)]
enum W {
    Hole,
    Const(Name),
    App(Rc<W>, Rc<W>),
    Forall(Rc<W>, Rc<W>),
    /// `Prop`, `Type` or another sort.
    Sort(u8),
}

/// `mkBaseNameCore`'s and `mkBaseNameAux`'s state: the terms already named and the constants the name mentions.
#[derive(Default)]
struct NameState {
    seen: rustc_hash::FxHashSet<Rc<W>>,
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
    fn visit(&mut self, names: &crate::name::Names, w: &Rc<W>, omit_top_forall: bool) -> String {
        if self.seen.contains(w) {
            return String::new();
        }
        let s = match &**w {
            W::Const(n) => {
                if !self.consts.contains(n) {
                    self.consts.push(*n);
                }
                match names.part(names.erase_macro_scopes(*n)) {
                    Part::Str(s) if !n.is_anon() => recase(names.sym_str(s), true),
                    _ => String::new(),
                }
            }
            W::App(f, x) => {
                let a = self.visit(names, f, false);
                a + &self.visit(names, x, false)
            }
            W::Forall(ty, body) => {
                let sty = self.visit(names, ty, false);
                if omit_top_forall && sty.is_empty() { self.visit(names, body, true) } else { "Forall".to_string() + &sty + &self.visit(names, body, false) }
            }
            W::Sort(0) => "Prop".into(),
            W::Sort(1) => "Type".into(),
            W::Sort(_) => "Sort".into(),
            W::Hole => String::new(),
        };
        self.seen.insert(w.clone());
        s
    }
    /// `mkBaseNameAux`: the top-level foralls named with `Of`, after the body.
    fn base(&mut self, names: &crate::name::Names, w: &Rc<W>) -> String {
        let mut foralls = Vec::new();
        let mut binders = Vec::new();
        let mut e = w.clone();
        while let W::Forall(ty, body) = &*e {
            binders.push(ty.clone());
            let next = body.clone();
            e = next;
        }
        let sb = self.visit(names, &e, false);
        for ty in binders.iter().rev() {
            let st = self.visit(names, ty, true);
            if !st.is_empty() {
                foralls.push(format!("Of{st}"));
            }
        }
        foralls.reverse();
        sb + &foralls.concat()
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
        if d.arg(3).nargs() > 0 {
            return Ok(c.clone());
        }
        let sig = d.arg(4);
        // The previous declaration's name is hidden until the next one sets its own.
        self.m.set_hidden(&[]);
        let name = self.mk_instance_name(sig.arg(0).args(), &sig.arg(1).arg(1))?;
        let (null, decl_id) = (self.k.null, self.m.n("Lean.Parser.Command.declId"));
        let id = Syntax::node(null, vec![Syntax::node(decl_id, vec![Syntax::ident(name), Syntax::node(null, Vec::new())])]);
        let mut args = d.args().to_vec();
        args[3] = id;
        let mut cargs = c.args().to_vec();
        cargs[1] = Syntax::node(d.kind(), args);
        Ok(Syntax::node(c.kind(), cargs))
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
                let t = me.elab_type(ty)?;
                let t = me.m.instantiate_mvars(t);
                let t = me.m.mk_forall(&xs, t)?;
                me.base_name_with_suffix("inst", t)
            })?;
            Ok(name)
        })();
        self.m.set_lctx(lctx);
        self.level_names = univs;
        self.section_fvars = section_fvars;
        self.reset();
        self.restore_elab(&saved);
        // `mkBaseNameWithSuffix'`: when the binders or type do not elaborate on their own, `mkFreshUserName `inst`.
        let name = match name {
            Ok(n) => n,
            Err(_) => {
                let inst = self.m.n("inst");
                let k = self.fresh_macro_scope();
                self.add_scope(inst, k)
            }
        };
        self.unused_base_name(name)
    }

    /// `mkUnusedBaseName`: `name`, or `name_i` for the first `i` from 1 on, whichever the current namespace does not
    /// have yet, in its private or its public form (`Macro.hasDecl`).
    pub(super) fn unused_base_name(&mut self, name: Name) -> R<Name> {
        let ns = self.scope.ns;
        let taken = |me: &mut Self, n: Name| {
            let full = me.m.st().names.append(ns, n);
            let private = me.mk_private_name(full);
            me.m.find(full).is_some() || me.m.find(private).is_some()
        };
        if !taken(self, name) {
            return Ok(name);
        }
        let base = self.m.st_ref().names.display(name);
        for i in 1.. {
            let n = self.m.st().names.str(Name::ANON, &format!("{base}_{i}"));
            if !taken(self, n) {
                return Ok(n);
            }
        }
        unreachable!()
    }

    /// `mkBaseNameWithSuffix pre type`: the winnowed type named, with the project's module suffix when the name
    /// mentions nothing of the current module or project.
    pub(super) fn base_name_with_suffix(&mut self, pre: &str, ty: Expr) -> R<Name> {
        let ty = self.m.instantiate_mvars(ty);
        if self.has_hygienic_const(ty) {
            return err("instance name: the type mentions a constant with macro scopes (mkFreshUserName)");
        }
        let mut st = NameState::default();
        // `visitNamespace`: each prefix of the namespace that is a constant counts as seen.
        let mut ns = self.scope.ns;
        while !ns.is_anon() {
            if matches!(self.m.st_ref().names.part(ns), Part::Str(_)) && self.m.find(ns).is_some() {
                st.seen.insert(Rc::new(W::Const(ns)));
                st.consts.push(ns);
            }
            ns = self.m.st_ref().names.prefix(ns);
        }
        let mut cache = rustc_hash::FxHashMap::default();
        let w = self.winnow(ty, &mut cache)?;
        let body = st.base(&self.m.st_ref().names, &w);
        let name = format!("{pre}{body}");
        let project = self.m.st_ref().names.root(self.module);
        let modules: Vec<Option<Name>> = st.consts.iter().map(|&c| self.m.module_of(c)).collect();
        let module_local = modules.iter().any(|m| m.is_none());
        let project_local = module_local || modules.iter().any(|m| m.is_some_and(|m| self.m.st_ref().names.root(m) == project));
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
        Ok(self.m.st().names.str(Name::ANON, &name))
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
        let field = match self.m.st_ref().names.part(c) {
            Part::Str(s) => self.m.st_ref().names.sym_str(s).to_string(),
            Part::Num(_) => return None,
        };
        let info = *self.m.info().projections.get(&c)?;
        if args.len() != info.nparams as usize + 1 {
            return None;
        }
        let crate::env::Kind::Ctor { induct, .. } = self.m.find(info.ctor)?.kind else { return None };
        let field = self.m.n(&field);
        self.m.info().structures.get(&induct)?.field(field)?.subobject?;
        args.last().copied()
    }

    /// `isTypeFormer`: whether `e`'s type is a sort after its binders.
    fn is_type_former(&mut self, e: Expr) -> R<bool> {
        let t = self.m.infer(e)?;
        let lctx = self.m.lctx();
        let (_, b) = self.m.forall_telescope_reducing(t);
        let b = self.m.whnf(b);
        self.m.set_lctx(lctx);
        Ok(matches!(self.m.st_ref().get(b), E::Sort(_)))
    }

    /// `winnowExpr`: the parts of `e` that name it, proofs and implicit arguments other than types left out.
    fn winnow(&mut self, e: Expr, cache: &mut rustc_hash::FxHashMap<Expr, Rc<W>>) -> R<Rc<W>> {
        if let Some(w) = cache.get(&e) {
            return Ok(w.clone());
        }
        let w = self.winnow_core(e, cache)?;
        cache.insert(e, w.clone());
        Ok(w)
    }

    fn winnow_core(&mut self, e: Expr, cache: &mut rustc_hash::FxHashMap<Expr, Rc<W>>) -> R<Rc<W>> {
        if self.m.is_proof(e) {
            return Ok(Rc::new(W::Hole));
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
                        w = Rc::new(W::App(w, a));
                    }
                }
                w
            }
            E::Pi(n, bi, ty, body) => {
                let x = self.m.push_local(n, ty, None, bi, false);
                let ty_w = if self.m.st_ref().ex.lbr(body) > 0 { Rc::new(W::Hole) } else { self.winnow(ty, cache)? };
                let b = self.m.st().instantiate1(body, x);
                let body_w = self.winnow(b, cache)?;
                Rc::new(W::Forall(ty_w, body_w))
            }
            E::Lam(n, bi, ty, body) => {
                if let Some(f) = eta_expanded_strict(self.m.st_ref(), e) {
                    return self.winnow(f, cache);
                }
                let x = self.m.push_local(n, ty, None, bi, false);
                let b = self.m.st().instantiate1(body, x);
                self.winnow(b, cache)?
            }
            E::Let(_, _, v, b, _) => {
                let b = self.m.st().instantiate1(b, v);
                self.winnow(b, cache)?
            }
            E::Sort(l) => {
                let l = self.m.st_ref().lv.get(l);
                let k = match l {
                    crate::level::LNode::Zero => 0,
                    crate::level::LNode::Succ(_) => 1,
                    _ => 2,
                };
                Rc::new(W::Sort(k))
            }
            E::Const(c, _) => Rc::new(W::Const(c)),
            E::MData(_, x) => self.winnow(x, cache)?,
            _ => Rc::new(W::Hole),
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
        AttrKind::of(&inst.arg(0)).require_global("default_instance")?;
        let name = self.m.st_ref().names.display(decl);
        let Some(ty) = self.m.find(decl).map(|c| c.ty) else { return err(format!("Unknown constant `{name}`")); };
        let saved = self.m.lctx();
        let (_, target) = self.m.forall_telescope_reducing(ty);
        let class = self.m.st_ref().head_const(target);
        self.m.set_lctx(saved);
        let Some(class) = class else {
            return err(format!("invalid default instance `{name}`, type must be of the form `(C ...)` where `C` is a type class"));
        };
        if !self.m.info().classes.contains_key(&class) {
            let class = self.m.st_ref().names.display(class);
            return err(format!("invalid default instance `{name}`, it has type `({class} ...)`, but `{class}` is not a type class"));
        }
        self.new_entries.push(crate::record::Record::DefaultInstance { name: decl, class, priority: prio });
        self.publish_pending_entries();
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
