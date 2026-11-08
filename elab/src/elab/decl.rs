//! Scope commands and declarations (Lean's `Command.lean`, `MutualDef.lean`).
use crate::core::Core;
use super::{Elab, OpenDecl, Postpone, Scope};
use crate::expr::{E, Expr, BI};
use crate::info::Red;
use crate::level::{LNode, Level};
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// A section variable: one bound name with its binder syntax.
#[derive(Clone, Debug)]
pub struct Var {
    pub name: Name,
    pub bi: BI,
    pub ty: Syntax,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Theorem,
    Def,
    Abbrev,
    Instance,
    /// An opaque constant (a `partial def`).
    Opaque,
}

pub struct Elaborated {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub kind: DeclKind,
    /// The number of auxiliary declarations added before the declaration itself.
    pub aux_before: usize,
}

/// An entry of the elaboration data an auxiliary declaration replaced.
pub enum AuxRestore {
    Matcher(Name, Option<crate::info::MatcherInfo>),
    Red(Name, Option<crate::info::Red>),
}

/// A declaration the elaboration of the current one added (a matcher, a `where` helper, an equation lemma), under
/// the name Lean gives it.
pub struct AuxDecl {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub kind: AuxKind,
}

/// What an auxiliary declaration is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuxKind {
    Thm,
    /// A definition with its reducibility hints.
    Def(crate::env::Hints),
    Opaque,
}

impl<C: Core> Elab<C> {
    /// Add an auxiliary declaration of the current declaration (a matcher when `matcher` is given, with the
    /// reducibility `red`): later elaboration sees it in place of the hidden stock constant of the same name, and
    /// the gate checks it.
    pub fn add_aux_decl(&mut self, d: AuxDecl, matcher: Option<crate::info::MatcherInfo>, red: Option<Red>) {
        let kind = match d.kind {
            AuxKind::Thm => crate::env::Kind::Thm { value: d.value },
            AuxKind::Def(hints) => crate::env::Kind::Def { value: d.value, hints },
            AuxKind::Opaque => crate::env::Kind::Opaque { value: d.value },
        };
        self.m.add_aux(crate::env::Const { name: d.name, lparams: d.lparams.clone(), ty: d.ty, kind, unsafe_: false });
        if let Some(mi) = matcher {
            let prev = self.m.info_mut().matchers.insert(d.name, mi);
            self.aux_restore.push(AuxRestore::Matcher(d.name, prev));
        }
        if let Some(r) = red {
            let prev = self.m.info_mut().red.insert(d.name, r);
            self.aux_restore.push(AuxRestore::Red(d.name, prev));
        }
        self.aux_decls.push(d);
    }

    /// Lean's `withDeclNameForAuxNaming`: run `f` with auxiliary declarations named after `base`, the name
    /// generator's index reset unless the base is unchanged.
    pub fn with_aux_name_base<T>(&mut self, base: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.aux_name_base, base);
        let saved_idx = self.aux_name_idx;
        if saved != base {
            self.aux_name_idx = 1;
        }
        let r = f(self);
        self.aux_name_base = saved;
        self.aux_name_idx = saved_idx;
        r
    }

    /// Lean's `mkAuxDeclName (kind)`: `D.kind_i` from the declaration name generator, whose index is shared by every
    /// kind and moves past existing names; private (`_private.M.0.D.kind_i`) in a `module` file outside an exporting
    /// context.
    pub fn mk_aux_decl_name(&mut self, kind: &str) -> Name {
        loop {
            let base = self.aux_name_base;
            let n = self.m.st().names.str(base, &format!("{kind}_{}", self.aux_name_idx));
            let n = if self.module_file && !self.exporting && !self.is_private_name(n) { self.mk_private_name(n) } else { n };
            if !self.aux_name_conflict(n) {
                return n;
            }
            self.aux_name_idx += 1;
        }
    }

    fn is_private_name(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        let r = names.root(n);
        names.display(r) == "_private"
    }

    /// Lean's `mkPrivateName`: `_private.M.0.n` for the declaration's module `M`.
    fn mk_private_name(&mut self, n: Name) -> Name {
        let mut p = self.m.n("_private");
        for part in self.m.st().names.parts(self.module) {
            p = self.m.st().names.mk(p, part);
        }
        p = self.m.st().names.num(p, 0);
        for part in self.m.st().names.parts(n) {
            p = self.m.st().names.mk(p, part);
        }
        p
    }

    /// Whether `n`, its private form or its public form names a constant (`isConflict`): the declaration's own
    /// auxiliary declarations so far, or a constant other than the stock ones it hides.
    fn aux_name_conflict(&mut self, n: Name) -> bool {
        let taken = |me: &mut Self, x: Name| me.aux_decls.iter().any(|d| d.name == x) || (!me.m.is_hidden(x) && me.m.find(x).is_some());
        if taken(self, n) {
            return true;
        }
        if self.is_private_name(n) {
            let user = self.private_to_user_name(n);
            taken(self, user)
        } else {
            let p = self.mk_private_name(n);
            taken(self, p)
        }
    }

    /// Lean's `privateToUserName`: `n` without its `_private.M.0` prefix.
    fn private_to_user_name(&mut self, n: Name) -> Name {
        let parts = self.m.st().names.parts(n);
        let Some(k) = parts.iter().position(|p| matches!(p, crate::name::Part::Num(0))) else { return n };
        let mut out = Name::ANON;
        for &p in &parts[k + 1..] {
            out = self.m.st().names.mk(out, p);
        }
        out
    }

    /// Add a constant realized for an older declaration (an equation lemma Lean makes on demand): later elaboration
    /// of the current declaration sees it, and it is not the command's own, so the gate does not check it.
    pub fn add_realized(&mut self, c: crate::env::Const) {
        self.m.add_aux(c);
    }

    /// The hints Lean gives a definition it adds with `mkDefinitionValInferringUnsafe` and regular hints:
    /// one more than `getMaxHeight`, the largest height of the regular definitions its value mentions.
    pub fn regular_hints(&self, e: Expr) -> crate::env::Hints {
        crate::env::Hints::Regular(self.max_height(e) + 1)
    }
    fn max_height(&self, e: Expr) -> u32 {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        let mut h = 0;
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::Const(c, _) => {
                    if let Some(crate::env::Kind::Def { hints: crate::env::Hints::Regular(k), .. }) = self.m.const_kind(c) {
                        h = h.max(*k);
                    }
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        h
    }

    /// The value of a `prio` (Lean's `evalPrio`): a numeral, `default`, `low`, `mid`, `high`, sums,
    /// differences and parentheses.
    fn priority(&self, stx: &Syntax) -> R<u32> {
        if let Some(a) = stx.atom_val() {
            return match a {
                "default" => Ok(1000),
                "low" => Ok(100),
                "mid" => Ok(500),
                "high" => Ok(10000),
                _ => a.parse().map_err(|_| crate::meta::Ex::Error(format!("invalid priority {a}"))),
            };
        }
        let args = stx.args();
        match args {
            [x] => self.priority(x),
            [l, op, r] if op.atom_val() == Some("+") => Ok(self.priority(l)? + self.priority(r)?),
            [l, op, r] if op.atom_val() == Some("-") => Ok(self.priority(l)?.saturating_sub(self.priority(r)?)),
            [open, x, close] if open.atom_val() == Some("(") && close.atom_val() == Some(")") => self.priority(x),
            _ => err("invalid priority"),
        }
    }

    /// Interpret the preamble's scope commands.
    pub fn process_preamble(&mut self, cmds: &[Syntax]) -> R<Vec<Var>> {
        self.scope = Scope::default();
        let mut vars: Vec<Var> = Vec::new();
        for c in cmds {
            let k = c.kind();
            if k == self.k.namespace {
                let id = c.arg(1).ident_name().unwrap_or(Name::ANON);
                for p in self.m.st().names.parts(id) {
                    self.scope.ns = self.m.st().names.mk(self.scope.ns, p);
                    let ns = self.scope.ns;
                    self.scope.active.push(ns);
                }
            } else if k == self.k.section || k == self.k.noncomputable_section {
                // `@[expose] section`.
                if c.arg(0).arg(0).has_atom("expose") {
                    self.scope.expose = true;
                }
            } else if k == self.k.open {
                self.process_open(&c.arg(1))?;
            } else if k == self.k.variable {
                for b in c.arg(1).args() {
                    self.add_variable(&mut vars, b)?;
                }
            } else if k == self.k.universe {
                for u in c.arg(1).args() {
                    if let Some(n) = u.ident_name() {
                        self.scope.univs.push(n);
                    }
                }
            } else if k == self.k.include {
                for u in c.arg(1).args() {
                    if let Some(n) = u.ident_name() {
                        self.scope.includes.push(n);
                        self.scope.omits.retain(|&x| x != n);
                    }
                }
            } else if k == self.k.omit {
                for u in c.arg(1).args() {
                    if let Some(n) = u.ident_name() {
                        self.scope.omits.push(n);
                        self.scope.includes.retain(|&x| x != n);
                    } else if u.kind() == self.k.inst_binder {
                        // `[x : T]` omits `x`; `[T]` the variables declared so far whose type is `T`.
                        match u.arg(1).arg(0).ident_name() {
                            Some(n) => {
                                self.scope.omits.push(n);
                                self.scope.includes.retain(|&x| x != n);
                            }
                            None => self.scope.omit_types.push((u.arg(2), vars.len())),
                        }
                    }
                }
            } else if k == self.k.attribute {
                self.process_attribute(c)?;
            } else if k == self.k.set_option {
                let name = c.arg(1).ident_name().map(|n| self.m.st().names.display(n)).unwrap_or_default();
                let value = self.text(&c.arg(2)).trim().to_string();
                self.m.opts_mut().set(&name, &value);
            }
        }
        Ok(vars)
    }

    pub(super) fn process_open(&mut self, o: &Syntax) -> R<()> {
        let k = o.kind();
        if k == self.k.open_simple {
            for id in o.arg(0).args() {
                let n = id.ident_name().unwrap_or(Name::ANON);
                for ns in self.resolve_namespace(n)? {
                    self.scope.opens.push(OpenDecl::Simple(ns, Vec::new()));
                    self.scope.active.push(ns);
                }
            }
        } else if k == self.k.open_scoped {
            for id in o.arg(1).args() {
                let n = id.ident_name().unwrap_or(Name::ANON);
                for ns in self.resolve_namespace(n)? {
                    self.scope.active.push(ns);
                }
            }
        } else if k == self.k.open_only {
            let n = o.arg(0).ident_name().unwrap_or(Name::ANON);
            let ns = self.resolve_namespace(n)?[0];
            for id in o.arg(2).args() {
                if let Some(x) = id.ident_name() {
                    let full = self.m.st().names.append(ns, x);
                    self.scope.opens.push(OpenDecl::Explicit(x, full));
                }
            }
        } else if k == self.k.open_hiding {
            let n = o.arg(0).ident_name().unwrap_or(Name::ANON);
            let ns = self.resolve_namespace(n)?[0];
            let hidden: Vec<Name> = o.arg(2).args().iter().filter_map(|i| i.ident_name()).collect();
            self.scope.opens.push(OpenDecl::Simple(ns, hidden));
            self.scope.active.push(ns);
        } else if k == self.k.open_renaming {
            let n = o.arg(0).ident_name().unwrap_or(Name::ANON);
            let ns = self.resolve_namespace(n)?[0];
            for item in o.arg(2).args() {
                if item.kind() == self.k.open_renaming_item {
                    let from = item.arg(0).ident_name().unwrap_or(Name::ANON);
                    let to = item.arg(2).ident_name().unwrap_or(Name::ANON);
                    let full = self.m.st().names.append(ns, from);
                    self.scope.opens.push(OpenDecl::Explicit(to, full));
                }
            }
        }
        Ok(())
    }

    fn process_attribute(&mut self, c: &Syntax) -> R<()> {
        let targets: Vec<Name> = c.arg(4).args().iter().filter_map(|i| i.ident_name()).collect();
        for a in c.arg(2).args() {
            if a.kind() == self.k.erase_attr {
                let what = a.text(&self.m.st().names);
                if what.contains("simp") {
                    for &t in &targets {
                        for (n, _) in self.resolve_global(t) {
                            self.scope.erased_simp.push(n);
                        }
                    }
                }
                if what.contains("instance") {
                    for &t in &targets {
                        let rs = self.resolve_global(t);
                        for (n, _) in rs {
                            self.scope.erased_instances.push(n);
                        }
                    }
                }
                continue;
            }
            if a.kind() != self.k.attr_instance {
                continue;
            }
            let local = a.arg(0).has_atom("local") || a.arg(0).has_atom("scoped");
            let attr = a.arg(1);
            let name = attr.head_token(&self.m.st().names);
            let red = match name.as_str() {
                "instance" => {
                    if local {
                        let prio = if attr.arg(1).nargs() > 0 { self.priority(&attr.arg(1).arg(0))? } else { 1000 };
                        for &t in &targets {
                            let rs = self.resolve_global(t);
                            for (n, _) in rs {
                                self.scope.local_instances.push((n, prio));
                            }
                        }
                    }
                    continue;
                }
                "irreducible" => Red::Irreducible,
                "reducible" => Red::Reducible,
                "semireducible" => Red::Semireducible,
                "instance_reducible" => Red::InstanceReducible,
                "implicit_reducible" => Red::ImplicitReducible,
                _ => continue,
            };
            if local {
                for &t in &targets {
                    let rs = self.resolve_global(t);
                    for (n, _) in rs {
                        self.scope.local_red.push((n, red));
                    }
                }
            }
        }
        Ok(())
    }

    fn add_variable(&mut self, vars: &mut Vec<Var>, b: &Syntax) -> R<()> {
        let k = b.kind();
        // Without a type, identifiers naming variables update their binder annotation (Lean's
        // `replaceBinderAnnotation`); the others are new variables.
        let untyped = (k == self.k.explicit_binder || k == self.k.implicit_binder || k == self.k.strict_implicit_binder)
            && b.arg(2).nargs() == 0
            && b.arg(1).args().iter().all(|i| i.ident_name().is_some());
        if untyped && b.arg(1).args().iter().any(|i| vars.iter().any(|v| Some(v.name) == i.ident_name())) {
            let bi = if k == self.k.explicit_binder {
                BI::Default
            } else if k == self.k.implicit_binder {
                BI::Implicit
            } else {
                BI::StrictImplicit
            };
            let mut new = Vec::new();
            for i in b.arg(1).args() {
                let n = i.ident_name().unwrap();
                match vars.iter_mut().rev().find(|v| v.name == n) {
                    Some(v) => v.bi = bi,
                    None => new.push(n),
                }
            }
            for name in new {
                let ty = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
                vars.push(Var { name, bi, ty });
            }
            return Ok(());
        }
        for v in self.binder_views(b)? {
            vars.push(Var { name: v.id, bi: v.bi, ty: v.ty });
        }
        Ok(())
    }

    /// Activate scoped instances and local attributes for the declaration.
    fn apply_scope_attrs(&mut self) -> Vec<(Name, Red)> {
        let mut undo = Vec::new();
        for &(n, r) in &self.scope.local_red.clone() {
            let old = self.m.info().red(n);
            undo.push((n, old));
            self.m.info_mut().red.insert(n, r);
        }
        undo
    }

    /// Elaborate a declaration of the corpus.
    pub fn elab_declaration(&mut self, stx: &Syntax, vars: &[Var]) -> R<Elaborated> {
        let d = stx.arg(1);
        let k = d.kind();
        let kind = if k == self.k.theorem {
            DeclKind::Theorem
        } else if k == self.k.definition {
            DeclKind::Def
        } else if k == self.k.abbrev {
            DeclKind::Abbrev
        } else if k == self.k.instance {
            DeclKind::Instance
        } else {
            return err("unsupported declaration kind");
        };
        let (decl_id, sig, val) = match kind {
            DeclKind::Instance => (d.arg(3).arg(0), d.arg(4), d.arg(5)),
            _ => (d.arg(1), d.arg(2), d.arg(3)),
        };
        // Lean's `declValToTerm`: the body, `declValEqns` as `@fun x₁ … xₙ => match x₁, …, xₙ with alts`.
        let body_stx = if val.kind() == self.k.decl_val_simple {
            val.arg(1)
        } else if val.kind() == self.k.decl_val_eqns {
            let maw = val.arg(0);
            if maw.arg(2).nargs() > 0 {
                return err("unsupported declaration body: where declarations");
            }
            self.expand_match_alts_into_match(&maw.arg(0), true)
        } else {
            return err("unsupported declaration body");
        };
        // `def A.b` elaborates inside namespace `A`.
        let mut decl_univs: Vec<Name> = Vec::new();
        if !decl_id.is_missing() {
            let id = decl_id.arg(0).ident_name().unwrap_or(Name::ANON);
            let id = self.m.st().names.erase_macro_scopes(id);
            let root = self.m.k().root_prefix;
            if !self.m.st().names.prefix(id).is_anon() && self.m.st().names.root(id) != root {
                let pre = self.m.st().names.prefix(id);
                for p in self.m.st().names.parts(pre) {
                    self.scope.ns = self.m.st().names.mk(self.scope.ns, p);
                    let ns = self.scope.ns;
                    self.scope.active.push(ns);
                }
            }
            let us = decl_id.arg(1);
            if us.nargs() > 0 {
                for u in us.arg(1).args() {
                    if let Some(n) = u.ident_name() {
                        decl_univs.push(n);
                    }
                }
            }
        }
        let mut user_univs = self.scope.univs.clone();
        user_univs.extend(decl_univs);
        self.level_names = user_univs;

        // Lean's `@[expose]`/`@[no_expose]` on the declaration.
        let mods = stx.arg(0);
        let attr_expose = if mods.has_atom("no_expose") || mods.arg(1).args().iter().any(|a| a.head_token(&self.m.st().names) == "no_expose") {
            Some(false)
        } else if mods.arg(1).args().iter().any(|a| a.head_token(&self.m.st().names) == "expose") {
            Some(true)
        } else {
            None
        };
        let undo = self.apply_scope_attrs();
        let r = self.elab_decl_core(kind, &sig, &body_stx, vars, attr_expose);
        for (n, r) in undo {
            self.m.info_mut().red.insert(n, r);
        }
        r
    }

    fn elab_decl_core(&mut self, kind: DeclKind, sig: &Syntax, body_stx: &Syntax, vars: &[Var], attr_expose: Option<bool>) -> R<Elaborated> {
        // Section variables (Lean's `runTermElabM`), auto-bound implicits first.
        let (var_fvars, var_autos) = self.with_auto_bound(|me| {
            let mut xs = Vec::new();
            for v in vars {
                let t = me.elab_type(&v.ty)?;
                me.synthesize(Postpone::Yes)?;
                xs.push(me.m.push_local(v.name, t, None, v.bi, false));
            }
            me.synthesize(Postpone::No)?;
            Ok(xs)
        })?;
        let var_fvars = self.add_auto_bound(var_autos, var_fvars)?;
        let var_names: Vec<Name> = var_fvars.iter().map(|&x| self.m.fdecl(self.m.fvar_id(x)).name).collect();
        let n_autos = var_fvars.len() - vars.len();
        // `omit [T]`, resolved against the variables as Lean's `elabOmit` does.
        let mut omitted: Vec<u32> = Vec::new();
        for (stx, n) in self.scope.omit_types.clone() {
            let t = self.elab_type(&stx)?;
            self.synthesize(Postpone::No)?;
            for &x in &var_fvars[..n_autos + n] {
                let xt = self.m.fdecl(self.m.fvar_id(x)).ty;
                let s = self.m.save();
                let same = self.m.is_def_eq(t, xt)?;
                self.m.restore(s);
                if same {
                    omitted.push(self.m.fvar_id(x));
                }
            }
        }
        // Header (Lean's `elabHeaders`).
        let binders: Vec<Syntax> = sig.arg(0).args().to_vec();
        let ty_spec = sig.arg(1);
        let ty_stx = if ty_spec.kind() == self.k.type_spec {
            Some(ty_spec.arg(1))
        } else if ty_spec.nargs() > 0 {
            Some(ty_spec.arg(0).arg(1))
        } else {
            None
        };
        let ((bfvars, ty), autos) = self.with_auto_bound(|me| {
            let bfvars = me.elab_binders(&binders)?;
            let ty = match &ty_stx {
                Some(t) => me.elab_type(t)?,
                None => me.m.new_type_mvar(),
            };
            me.synthesize(Postpone::No)?;
            Ok((bfvars, ty))
        })?;
        let bfvars = self.add_auto_bound(autos, bfvars)?;
        let ty = self.m.instantiate_mvars(ty);
        let mut header = self.m.mk_forall(&bfvars, ty)?;
        let is_prop = {
            let t = self.m.infer(header)?;
            let t = self.m.whnf(t);
            self.m.st().get(t) == E::Sort(Level(0))
        };
        let thm_like = kind == DeclKind::Theorem || is_prop;
        if thm_like {
            header = self.level_mvar_to_param(header, true);
        }
        // Lean's `allUserLevelNames`: the universe names once the header is elaborated.
        let user_univs = self.level_names.clone();
        // Section variables of the declaration.
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        let used_for_thm = if kind == DeclKind::Theorem { Some(self.header_sec_vars(&var_ids, header, &var_names, &omitted)?) } else { None };
        // Body.
        let saved = self.m.lctx();
        if let Some(used) = &used_for_thm {
            let erase: Vec<u32> = var_ids.iter().copied().filter(|x| !used.contains(x)).collect();
            let c = self.m.ctx_erase(self.m.lctx(), &erase);
            self.m.set_lctx(c);
        }
        // Lean's `finishElab`: the body is elaborated outside the exporting context unless the declaration is
        // exposed: an `abbrev`, an instance of a non-proposition, a definition in an `@[expose] section`, or
        // `@[expose]`.
        let exposed = match attr_expose {
            Some(e) => e,
            None => match kind {
                DeclKind::Abbrev => true,
                DeclKind::Instance => !self.m.is_prop(ty),
                DeclKind::Def => self.scope.expose,
                DeclKind::Theorem | DeclKind::Opaque => false,
            },
        };
        self.exporting = self.exporting && exposed;
        let body = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let v = self.elab_ensuring(body_stx, Some(ty))?;
            self.synthesize(Postpone::No)?;
            Ok(self.m.instantiate_mvars(v))
        })();
        self.m.set_lctx(saved);
        let body = body?;
        let header = self.m.instantiate_mvars(header);
        let value = self.m.mk_lambda(&bfvars, body)?;
        let value = self.m.instantiate_mvars(value);
        let used: Vec<u32> = match used_for_thm {
            Some(u) => u,
            None => self.used_vars(&var_ids, &[header, value]),
        };
        let used_ordered: Vec<u32> = var_ids.iter().copied().filter(|x| used.contains(x)).collect();
        let fty = self.m.mk_binding(false, &used_ordered, header, false)?;
        let fval = self.m.mk_binding(true, &used_ordered, value, false)?;
        let fty = self.level_mvar_to_param(fty, false);
        let fval = self.level_mvar_to_param(fval, false);
        let fty = self.m.instantiate_mvars(fty);
        let fval = self.m.instantiate_mvars(fval);
        if self.m.st().ex.has_any_mvar(fty) || self.m.st().ex.has_any_mvar(fval) {
            let which = if self.m.st().ex.has_any_mvar(fty) { "type" } else { "value" };
            return err(format!("don't know how to synthesize placeholder in {which}: {}", self.show(if which == "type" { fty } else { fval })));
        }
        if self.m.st().has_fvar(fty) || self.m.st().has_fvar(fval) {
            let mut names = Vec::new();
            let mut seen = rustc_hash::FxHashSet::default();
            let mut stack = vec![fty, fval];
            while let Some(e) = stack.pop() {
                if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
                    continue;
                }
                match self.m.st_ref().get(e) {
                    E::FVar(x) => names.push(self.m.st_ref().names.display(self.m.fdecl(x).name)),
                    E::App(f, a) => stack.extend([f, a]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                    E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                    _ => {}
                }
            }
            names.sort();
            names.dedup();
            return err(format!("elaborated term mentions free variables {}", names.join(", ")));
        }
        let lparams = self.sort_level_params(&user_univs, &[fty, fval]);
        Ok(Elaborated { lparams, ty: fty, value: fval, kind, aux_before: self.aux_decls.len() })
    }

    /// Lean's `withAutoBoundImplicit`: run `k`; when it meets an unbound name that may be bound
    /// implicitly, restore the state, add the name as an implicit local of a fresh type, and run `k`
    /// again. An unknown dotted identifier on the way is elaborated as `sorry`, as a later name may be bound
    /// and resolve it; a pass that ends without that fails with its error. Returns `k`'s result with the
    /// locals bound, oldest first.
    fn with_auto_bound<T>(&mut self, mut k: impl FnMut(&mut Self) -> R<T>) -> R<(T, Vec<Expr>)> {
        if !self.m.opts().auto_implicit {
            return Ok((k(self)?, Vec::new()));
        }
        let outer = self.auto_bound.replace(Vec::new());
        let outer_sorries = std::mem::take(&mut self.auto_bound_sorries);
        let r = loop {
            let s = self.save_elab();
            let lctx = self.m.lctx();
            self.auto_bound_sorries.clear();
            match k(self) {
                Err(Ex::AutoBound(n)) => {
                    self.restore_elab(&s);
                    self.m.set_lctx(lctx);
                    let t = self.m.new_type_mvar();
                    let x = self.m.push_local(n, t, None, BI::Implicit, false);
                    self.auto_bound.as_mut().unwrap().push(x);
                }
                // An identifier elaborated as `sorry` that no restart resolved is the pass's error.
                Ok(_) if !self.auto_bound_sorries.is_empty() => break err(self.auto_bound_sorries[0].clone()),
                r => break r,
            }
        };
        self.auto_bound_sorries = outer_sorries;
        let autos = std::mem::replace(&mut self.auto_bound, outer).unwrap();
        Ok((r?, autos))
    }

    /// Lean's `addAutoBoundImplicits` and `mkForallFVars'`: `autos ++ xs`, each auto-bound local
    /// preceded by the unassigned metavariables of its type (`collectUnassignedMVars`), which
    /// become implicit locals.
    fn add_auto_bound(&mut self, autos: Vec<Expr>, xs: Vec<Expr>) -> R<Vec<Expr>> {
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let mut r = Vec::new();
        for a in autos {
            let t = self.m.fdecl(self.m.fvar_id(a)).ty;
            self.bind_unassigned_mvars(t, &mut r);
            let t = self.m.instantiate_mvars(t);
            if self.fvars_of(t).iter().any(|f| ids.contains(f)) {
                return err(format!("invalid auto implicit argument {}, it depends on an explicitly provided argument", self.show(a)));
            }
            r.push(a);
        }
        r.extend(xs);
        Ok(r)
    }

    /// Bind each unassigned metavariable of `t`, after those of its type, to a new implicit local.
    fn bind_unassigned_mvars(&mut self, t: Expr, out: &mut Vec<Expr>) {
        for m in self.m.collect_mvars(t) {
            if self.m.is_assigned(m) {
                continue;
            }
            let mt = self.m.mdecl(m).ty;
            self.bind_unassigned_mvars(mt, out);
            let mt = self.m.instantiate_mvars(mt);
            let n = self.m.fresh_name("x._@._hyg");
            let x = self.m.push_local(n, mt, None, BI::Implicit, false);
            self.m.assign(m, x);
            out.push(x);
        }
    }

    /// Lean's `checkValidAutoBoundImplicitName` with `autoImplicit` on.
    pub fn auto_bound_name_ok(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        if !names.prefix(n).is_anon() {
            return false;
        }
        match names.last_str(n) {
            Some(s) => !s.is_empty() && (self.m.opts().relaxed_auto_implicit || auto_bound_suffix_ok(s)),
            None => false,
        }
    }

    /// Lean's `isValidAutoBoundLevelName`.
    pub fn auto_bound_level_ok(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        if !names.prefix(n).is_anon() {
            return false;
        }
        match names.last_str(n) {
            Some(s) => {
                !s.is_empty() && (self.m.opts().relaxed_auto_implicit || (s.starts_with(|c: char| c.is_ascii_lowercase()) && auto_bound_suffix_ok(s)))
            }
            None => false,
        }
    }

    /// Lean's `withHeaderSecVars`: variables used in the header, included,
    /// their dependencies, and instance variables whose types they cover.
    fn header_sec_vars(&mut self, var_ids: &[u32], header: Expr, var_names: &[Name], omitted: &[u32]) -> R<Vec<u32>> {
        let mut used = self.fvars_of(header);
        for (i, &x) in var_ids.iter().enumerate() {
            if self.scope.includes.contains(&var_names[i]) && !used.contains(&x) {
                used.push(x);
            }
        }
        self.add_dependencies(&mut used);
        for (i, &x) in var_ids.iter().enumerate() {
            if self.scope.omits.contains(&var_names[i]) || omitted.contains(&x) {
                continue;
            }
            if self.m.fdecl(x).bi == BI::Inst && !used.contains(&x) {
                let t = self.m.fdecl(x).ty;
                let fs = self.fvars_of(t);
                if fs.iter().all(|f| used.contains(f)) {
                    used.push(x);
                }
            }
        }
        Ok(used)
    }

    /// `removeUnused`: variables used by `es`, with dependencies.
    fn used_vars(&mut self, var_ids: &[u32], es: &[Expr]) -> Vec<u32> {
        let mut used = Vec::new();
        for &e in es {
            for f in self.fvars_of(e) {
                if !used.contains(&f) {
                    used.push(f);
                }
            }
        }
        // Dependencies, from the last variable backwards.
        for &x in var_ids.iter().rev() {
            if used.contains(&x) {
                let t = self.m.fdecl(x).ty;
                for f in self.fvars_of(t) {
                    if !used.contains(&f) {
                        used.push(f);
                    }
                }
            }
        }
        used
    }

    fn add_dependencies(&mut self, used: &mut Vec<u32>) {
        let mut i = 0;
        while i < used.len() {
            let x = used[i];
            let t = self.m.fdecl(x).ty;
            for f in self.fvars_of(t) {
                if !used.contains(&f) {
                    used.push(f);
                }
            }
            i += 1;
        }
    }

    pub fn fvars_of(&mut self, e: Expr) -> Vec<u32> {
        let e = self.m.instantiate_mvars(e);
        let mut out = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !self.m.st().has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.m.st().get(e) {
                E::FVar(x) => {
                    if !out.contains(&x) {
                        out.push(x)
                    }
                }
                E::App(f, a) => {
                    todo.push(a);
                    todo.push(f)
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    todo.push(b);
                    todo.push(t)
                }
                E::Let(_, t, v, b, _) => {
                    todo.push(b);
                    todo.push(v);
                    todo.push(t)
                }
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        out
    }

    /// `sortDeclLevelParams`: user universes in order, then the others by `Name.lt`.
    fn sort_level_params(&mut self, user: &[Name], es: &[Expr]) -> Vec<Name> {
        let mut used: Vec<Name> = Vec::new();
        for &e in es {
            self.collect_lparams(e, &mut used, &mut rustc_hash::FxHashSet::default());
        }
        let mut out: Vec<Name> = user.iter().copied().filter(|u| used.contains(u)).collect();
        let mut rest: Vec<Name> = used.into_iter().filter(|u| !user.contains(u)).collect();
        let names = &self.m.st().names;
        rest.sort_by(|a, b| {
            if crate::level::name_lt(names, *a, *b) {
                std::cmp::Ordering::Less
            } else if crate::level::name_lt(names, *b, *a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        out.extend(rest);
        out
    }
    pub fn collect_lparams_pub(&self, e: Expr, out: &mut Vec<Name>) {
        self.collect_lparams(e, out, &mut rustc_hash::FxHashSet::default());
    }
    fn collect_lparams(&self, e: Expr, out: &mut Vec<Name>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if !self.m.st_ref().ex.has_lparam(e) || !seen.insert(e) {
            return;
        }
        match self.m.st_ref().get(e) {
            E::Sort(l) => self.level_params_of(l, out),
            E::Const(_, us) => {
                for &l in self.m.st_ref().lv.list_get(us) {
                    self.level_params_of(l, out);
                }
            }
            E::App(f, a) => {
                self.collect_lparams(f, out, seen);
                self.collect_lparams(a, out, seen);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_lparams(t, out, seen);
                self.collect_lparams(b, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_lparams(t, out, seen);
                self.collect_lparams(v, out, seen);
                self.collect_lparams(b, out, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_lparams(x, out, seen),
            _ => {}
        }
    }
    fn level_params_of(&self, l: Level, out: &mut Vec<Name>) {
        match self.m.st_ref().lv.get(l) {
            LNode::Param(n) => {
                if !out.contains(&n) {
                    out.push(n)
                }
            }
            LNode::Succ(a) => self.level_params_of(a, out),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.level_params_of(a, out);
                self.level_params_of(b, out);
            }
            _ => {}
        }
    }
}

/// Lean's `isValidAutoBoundSuffix`: after the first character, digits, subscripts, `_` and `'` only.
fn auto_bound_suffix_ok(s: &str) -> bool {
    s.chars().skip(1).all(|c| {
        c.is_ascii_digit() || ('₀'..='₉').contains(&c) || (('ₐ'..='ₜ').contains(&c) && c != 'ₔ') || ('ᵢ'..='ᵪ').contains(&c) || c == '_' || c == '\''
    })
}
