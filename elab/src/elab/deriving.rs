//! Lean's `deriving` in a file build: `deriving` clauses of inductive types and structures, and the
//! `deriving instance … for …` command, run through native ports of Lean's deriving handlers
//! (`Lean.Elab.Deriving`). A handler adds the auxiliary definitions it builds as terms itself, and the commands
//! Lean's handler elaborates (instances, auxiliary functions) it renders as source text for the build to parse and
//! elaborate next in the same scope (`CommandEffects::commands`), under the names Lean's handler gives them.
//! Lean's hygienic names become escaped identifiers named after the instance, so that they are distinct across the
//! module and capture nothing.
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// An inductive type as a handler reads it (Lean's `InductiveVal`).
pub(super) struct Induct {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub nparams: usize,
    pub nindices: usize,
    pub ctors: Vec<Name>,
}

impl<C: Core> Elab<C> {
    /// A `deriving` clause (hook in `file_inductive`): each class's handler on the types `types`.
    pub(super) fn derive_clause(&mut self, c: &Syntax, types: &[Name]) -> R<()> {
        let d = c.arg(1);
        let slot = if d.kind() == self.k.inductive { d.arg(6) } else { d.arg(5) };
        if slot.arg(0).nargs() == 0 {
            return Ok(());
        }
        let classes: Vec<Syntax> = slot.arg(0).arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        for cls in classes {
            self.derive_class(&cls, types)?;
        }
        Ok(())
    }

    /// The `deriving instance C₁, … for T₁, …` command (hook in `elab_command_core`).
    pub(super) fn derive_command(&mut self, c: &Syntax) -> R<()> {
        if c.arg(1).nargs() > 0 {
            return err("deriving noncomputable instance not supported yet");
        }
        let classes: Vec<Syntax> = c.arg(3).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        let mut types = Vec::new();
        for t in c.arg(5).args().iter().filter(|a| a.atom_val().is_none()) {
            let Some(id) = t.ident_name() else { return err("deriving for a term that is no identifier not supported yet") };
            let n = self.resolve_global_const(id)?;
            if !matches!(self.m.find(n).map(|c| &c.kind), Some(crate::env::Kind::Induct { .. })) {
                return err("deriving for a definition (delta deriving) not supported yet");
            }
            types.push(n);
        }
        for cls in classes {
            self.derive_class(&cls, &types)?;
        }
        Ok(())
    }

    /// `realizeGlobalConstNoOverload`.
    fn resolve_global_const(&mut self, id: Name) -> R<Name> {
        let rs = self.resolve_global(id);
        match rs.as_slice() {
            [(n, fs)] if fs.is_empty() => Ok(*n),
            [] => err(format!("unknown constant '{}'", self.m.st_ref().names.display(id))),
            _ => err(format!("ambiguous identifier '{}'", self.m.st_ref().names.display(id))),
        }
    }

    /// A `derivingClass` (`@[expose]`? and the class) applied to `types` (`applyDerivingHandlers`).
    fn derive_class(&mut self, cls: &Syntax, types: &[Name]) -> R<()> {
        if cls.arg(0).nargs() > 0 {
            return err("deriving @[expose] not supported yet");
        }
        let Some(id) = cls.arg(1).ident_name() else { return err("deriving a class that is no identifier not supported yet") };
        let class = self.resolve_global_const(id)?;
        let name = self.m.st_ref().names.display(class);
        for &t in types {
            match name.as_str() {
                "Inhabited" => self.derive_inhabited(t)?,
                "BEq" => self.derive_beq(t)?,
                _ => return err(format!("deriving {name} not supported yet")),
            }
        }
        Ok(())
    }

    pub(super) fn induct(&self, n: Name) -> R<Induct> {
        let c = self.m.find(n).ok_or_else(|| Ex::Error(format!("unknown constant {}", self.m.st_ref().names.display(n))))?;
        let crate::env::Kind::Induct { nparams, nindices, ctors, .. } = &c.kind else { return err("not an inductive type") };
        Ok(Induct { name: n, lparams: c.lparams.clone(), ty: c.ty, nparams: *nparams as usize, nindices: *nindices as usize, ctors: ctors.clone() })
    }

    /// A constant's name as source text: `_root_.` and its escaped components.
    pub(super) fn src_name(&self, n: Name) -> R<String> {
        let names = &self.m.st_ref().names;
        if names.has_macro_scopes(n) {
            return err(format!("a deriving handler's command would name {}, which has macro scopes", names.display(n)));
        }
        Ok(format!("_root_.{}", crate::pretty::names::to_string(names, n)))
    }

    /// A hygienic name of a handler's command (`mkFreshUserName base`) as source text: an escaped identifier
    /// distinct across the module, after the instance it is for.
    pub(super) fn fresh_src(inst: &str, base: &str, i: usize) -> String {
        format!("«{base}✝{inst}.{i}»")
    }

    /// `mkInstName`: the name `mkInstanceName` gives the instance `class (@T a₁ … aₙ)` with the arguments implicit.
    pub(super) fn derived_inst_name(&mut self, class: &str, t: &Induct) -> R<Name> {
        let lctx = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(t.ty);
            let us: Vec<_> = t.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let head = self.m.st().cnst(t.name, &us);
            let ty = self.m.st().apps(head, &xs);
            let cls = self.m.n(class);
            let body = self.mk_app_class(cls, ty)?;
            let full = self.m.mk_forall(&xs, body)?;
            self.base_name_with_suffix("inst", full)
        })();
        self.m.set_lctx(lctx);
        let name = r?;
        self.unused_base_name(name)
    }

    /// Lean's `Inhabited` handler (`mkInhabitedInstanceHandler`): the first constructor, without and then with
    /// `Inhabited` hypotheses on the parameters, whose fields all have default values gives the auxiliary
    /// definition `instInhabitedT.default`, and the instance on it.
    fn derive_inhabited(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        for hyps in [false, true] {
            for &ctor in &ind.ctors {
                if self.inhabited_using(&ind, ctor, hyps)? {
                    return Ok(());
                }
            }
        }
        err(format!("failed to generate `Inhabited` instance for `{}`", self.m.st_ref().names.display(t)))
    }

    fn inhabited_using(&mut self, ind: &Induct, ctor: Name, hyps: bool) -> R<bool> {
        if self.m.info().structures.get(&ind.name).is_some_and(|s| s.fields.iter().any(|f| f.default.is_some())) {
            return err("deriving Inhabited for a structure with default field values not supported yet");
        }
        let inst = self.derived_inst_name("Inhabited", ind)?;
        let inst_str = self.m.st_ref().names.display(inst);
        let aux = {
            let d = self.m.n("default");
            let full = self.m.st().names.append(inst, d);
            self.m.st().names.append(self.scope.ns, full)
        };
        let lctx = self.m.lctx();
        let s = self.m.save();
        let r = self.inhabited_value(ind, ctor, hyps, &inst_str);
        let (aux_ty, aux_val, used) = match r {
            Ok(v) => v,
            Err(_) => {
                self.m.restore(s);
                self.m.set_lctx(lctx);
                return Ok(false);
            }
        };
        self.m.set_lctx(lctx);
        let hints = self.regular_hints(aux_val);
        let c = crate::env::Const { name: aux, lparams: ind.lparams.clone(), ty: aux_ty, kind: crate::env::Kind::Def { value: aux_val, hints }, unsafe_: false };
        let export = if !self.module_file || self.scope.expose { crate::modules::Exported::AsIs } else { crate::modules::Exported::Axiom };
        self.m.add_const(c, export);
        self.register_name_prefixes(aux)?;
        let added = self.m.env().get(aux).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        // The instance command (`mkInstanceCmdWith`).
        let mut binders = String::new();
        let mut args = String::new();
        for i in 0..ind.nparams + ind.nindices {
            let a = Self::fresh_src(&inst_str, "a", i + 1);
            binders.push_str(&format!(" {{{a}}}"));
            if used.contains(&i) {
                binders.push_str(&format!(" [_root_.Inhabited {a}]"));
            }
            args.push(' ');
            args.push_str(&a);
        }
        let inst_id = crate::pretty::names::to_string(&self.m.st_ref().names, inst);
        let cmd = format!("instance {inst_id}{binders} : _root_.Inhabited (@{}{args}) := ⟨{}⟩", self.src_name(ind.name)?, self.src_name(aux)?);
        self.effects.commands.push(cmd);
        Ok(true)
    }

    /// `mkDefaultValue`: the constructor applied to the parameters and to default values of its fields, abstracted
    /// over the type's arguments and the `Inhabited` hypotheses it uses; and their parameter positions.
    fn inhabited_value(&mut self, ind: &Induct, ctor: Name, hyps: bool, inst: &str) -> R<(Expr, Expr, Vec<usize>)> {
        let (xs, _) = self.m.forall_telescope_reducing(ind.ty);
        let inhabited = self.m.n("Inhabited");
        let mut insts = Vec::new();
        if hyps {
            for (i, &x) in xs[..ind.nparams].iter().enumerate() {
                let Ok(ty) = self.mk_app_class(inhabited, x) else { continue };
                if !self.m.is_type_correct(ty) {
                    continue;
                }
                let n = self.m.st().names.str(Name::ANON, &format!("inst✝{inst}.{}", i + 1));
                insts.push((i, self.m.push_local(n, ty, None, BI::Inst, false)));
            }
        }
        let us: Vec<_> = ind.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let head = self.m.st().cnst(ind.name, &us);
        let ty = self.m.st().apps(head, &xs);
        let ctor_c = self.m.st().cnst(ctor, &us);
        let val = self.m.st().apps(ctor_c, &xs[..ind.nparams]);
        let mut vt = self.m.infer(val)?;
        let mut args = Vec::new();
        loop {
            vt = self.m.whnf(vt);
            let E::Pi(_, _, d, b) = self.m.st_ref().get(vt) else { break };
            let x = self.m.new_mvar(d, crate::meta::MKind::Natural);
            args.push(x);
            vt = self.m.st().instantiate1(b, x);
        }
        if !self.m.is_def_eq(ty, vt)? {
            return err("cannot unify the type with the constructor's");
        }
        let val = self.m.st().apps(val, &args);
        for m in self.m.collect_mvars(val) {
            if self.m.is_assigned(m) {
                continue;
            }
            let t = self.m.mdecl(m).ty;
            let t = self.m.instantiate_mvars(t);
            let d = self.mk_default(t)?;
            self.m.assign(m, d);
        }
        let val = self.m.instantiate_mvars(val);
        if self.m.st_ref().has_mvar(val) {
            return err("default value contains metavariables");
        }
        let used: Vec<(usize, Expr)> = insts.into_iter().filter(|&(_, x)| self.uses_local(val, x)).collect();
        let mut binders = xs.clone();
        binders.extend(used.iter().map(|&(_, x)| x));
        // `withImplicitBinderInfos`: the type's arguments implicit.
        let lam = self.m.mk_lambda(&binders, val)?;
        let lam = implicit_binders(self.m.st(), lam, xs.len());
        let all = self.m.mk_forall(&binders, ty)?;
        let all = implicit_binders(self.m.st(), all, xs.len());
        Ok((all, lam, used.into_iter().map(|(i, _)| i).collect()))
    }

    /// `mkDefault`: `@Inhabited.default t inst` with the instance synthesized.
    fn mk_default(&mut self, t: Expr) -> R<Expr> {
        let u = self.m.get_level(t)?;
        let inhabited = self.m.n("Inhabited");
        let c = self.m.st().cnst(inhabited, &[u]);
        let cls = self.m.st().app(c, t);
        let inst = self.m.synth_instance(cls)?.ok_or_else(|| Ex::Error("failed to synthesize Inhabited".into()))?;
        let dflt = self.m.n("Inhabited.default");
        let d = self.m.st().cnst(dflt, &[u]);
        Ok(self.m.st().apps(d, &[t, inst]))
    }

    /// `mkAppM class #[arg]` for a class of one argument: its universe levels those that make `arg` fit.
    pub(super) fn mk_app_class(&mut self, class: Name, arg: Expr) -> R<Expr> {
        let n = self.m.find(class).map(|c| c.lparams.len()).ok_or_else(|| Ex::Error("unknown class".into()))?;
        let us: Vec<_> = (0..n).map(|_| self.m.new_lmvar()).collect();
        let c = self.m.st().cnst(class, &us);
        let ct = self.m.infer(c)?;
        let ct = self.m.whnf(ct);
        let E::Pi(_, _, d, _) = self.m.st_ref().get(ct) else { return err("a class of no argument") };
        let at = self.m.infer(arg)?;
        if !self.m.is_def_eq(at, d)? {
            return err("the argument does not fit the class");
        }
        let app = self.m.st().app(c, arg);
        Ok(self.m.instantiate_mvars(app))
    }

    fn uses_local(&self, e: Expr, x: Expr) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(y) = todo.pop() {
            if y == x {
                return true;
            }
            if !seen.insert(y) {
                continue;
            }
            match st.get(y) {
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, z) | E::MData(_, z) => todo.push(z),
                _ => {}
            }
        }
        false
    }
}

/// A handler's view of a constructor's fields: per field (in order) its name in the patterns of the two sides, and
/// what comparing it takes.
pub(super) struct FieldView {
    pub a: String,
    pub b: String,
    /// The field occurs in the constructor's result type (or a type of one that does): the second side's pattern is
    /// `.(a)`.
    pub dependent: bool,
    pub prop: bool,
    /// Its type is the inductive type itself.
    pub recursive: bool,
    /// A later field's type mentions it.
    pub used_later: bool,
}

/// `mkHeader className arity`: the binders `{a₁} … {aₙ}`, `[className aᵢ]` for the parameters where that is
/// type-correct, and `(x₁ : T a₁ … aₙ) …`; the argument names and target names.
pub(super) struct Header {
    pub binders: String,
    pub args: Vec<String>,
    pub targets: Vec<String>,
    pub target_type: String,
}

impl<C: Core> Elab<C> {
    pub(super) fn header(&mut self, class: &str, arity: usize, ind: &Induct, inst: &str) -> R<Header> {
        let mut fresh = 0;
        let mut next = |base: &str| {
            fresh += 1;
            Self::fresh_src(inst, base, fresh)
        };
        let args: Vec<String> = (0..ind.nparams + ind.nindices).map(|_| next("a")).collect();
        let mut binders: String = args.iter().map(|a| format!(" {{{a}}}")).collect();
        let cls = self.m.n(class);
        let cls_src = self.src_name(cls)?;
        for i in self.inst_implicit_params(class, ind)? {
            binders.push_str(&format!(" [{cls_src} {}]", args[i]));
        }
        let target_type = format!("(@{} {})", self.src_name(ind.name)?, args.join(" "));
        let targets: Vec<String> = (0..arity).map(|_| next("x")).collect();
        for t in &targets {
            binders.push_str(&format!(" ({t} : {target_type})"));
        }
        Ok(Header { binders, args, targets, target_type })
    }

    /// `mkInstImplicitBinders`: the parameters `p` for which `class p` is type-correct.
    pub(super) fn inst_implicit_params(&mut self, class: &str, ind: &Induct) -> R<Vec<usize>> {
        let cls = self.m.n(class);
        let lctx = self.m.lctx();
        let s = self.m.save();
        let (xs, _) = self.m.forall_telescope_reducing(ind.ty);
        let mut out = Vec::new();
        for (i, &x) in xs[..ind.nparams].iter().enumerate() {
            if let Ok(t) = self.mk_app_class(cls, x)
                && self.m.is_type_correct(t)
            {
                out.push(i);
            }
        }
        self.m.restore(s);
        self.m.set_lctx(lctx);
        Ok(out)
    }

    /// The fields of constructor `ctor` of `ind`, named for patterns.
    pub(super) fn field_views(&mut self, ind: &Induct, ctor: Name, inst: &str, k: &mut usize) -> R<Vec<FieldView>> {
        let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::Error("unknown constructor".into()))?;
        let lctx = self.m.lctx();
        let (xs, ty) = self.m.forall_telescope_reducing(c.ty);
        let ty = self.m.st().head_beta(ty);
        let fields = &xs[ind.nparams..];
        let mut out = Vec::new();
        for (i, &x) in fields.iter().enumerate() {
            let dependent = self.occurs_or_in_type(x, ty);
            let xt = self.m.infer(x)?;
            let prop = self.m.is_prop(xt);
            let recursive = self.m.st_ref().head_const(xt) == Some(ind.name);
            let mut used_later = false;
            for &y in &fields[i + 1..] {
                let yt = self.m.infer(y)?;
                if self.uses_local(yt, x) {
                    used_later = true;
                }
            }
            *k += 1;
            let a = Self::fresh_src(inst, "a", *k);
            let b = Self::fresh_src(inst, "b", *k);
            out.push(FieldView { a, b, dependent, prop, recursive, used_later });
        }
        self.m.set_lctx(lctx);
        Ok(out)
    }

    /// `occursOrInType`: `x` occurs in `t`, or in the type of a local `t` mentions.
    fn occurs_or_in_type(&mut self, x: Expr, t: Expr) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![t];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(y) = todo.pop() {
            if y == x {
                return true;
            }
            if !seen.insert(y) {
                continue;
            }
            match st.get(y) {
                E::FVar(i) => {
                    if self.uses_local(self.m.fdecl(i).ty, x) {
                        return true;
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, z) | E::MData(_, z) => todo.push(z),
                _ => {}
            }
        }
        false
    }

    /// `mkContext`'s checks of what the ports cover: one type, not nested, not mutual.
    pub(super) fn plain_inductive(&mut self, ind: &Induct, what: &str) -> R<()> {
        let c = self.m.find(ind.name).cloned().ok_or_else(|| Ex::Error("unknown type".into()))?;
        let crate::env::Kind::Induct { all, nnested, .. } = &c.kind else { return err("not an inductive type") };
        if all.len() != 1 || *nnested > 0 {
            return err(format!("deriving {what} for a mutual or nested inductive type not supported yet"));
        }
        Ok(())
    }

    /// The `instance` command of `mkInstanceCmds`: `instance inst {a…} [class aᵢ]… : class (@T a…) := ⟨fn⟩`.
    pub(super) fn instance_cmd(&mut self, class: &str, ind: &Induct, inst: Name, aux: Name, anon_ctor: bool) -> R<String> {
        let inst_str = self.m.st_ref().names.display(inst);
        let mut binders = String::new();
        let args: Vec<String> = (0..ind.nparams + ind.nindices).map(|i| Self::fresh_src(&format!("{inst_str}.inst"), "a", i + 1)).collect();
        for a in &args {
            binders.push_str(&format!(" {{{a}}}"));
        }
        let cls = self.m.n(class);
        let cls_src = self.src_name(cls)?;
        for i in self.inst_implicit_params(class, ind)? {
            binders.push_str(&format!(" [{cls_src} {}]", args[i]));
        }
        let inst_id = crate::pretty::names::to_string(&self.m.st_ref().names, inst);
        let aux_id = crate::pretty::names::to_string(&self.m.st_ref().names, aux);
        let val = if anon_ctor { format!("⟨{aux_id}⟩") } else { aux_id };
        Ok(format!("instance {inst_id}{binders} : {cls_src} (@{} {}) := {val}", self.src_name(ind.name)?, args.join(" ")))
    }

    /// Lean's `BEq` handler (`mkBEqInstance`): the auxiliary function `instBEqT.beq` comparing constructor by
    /// constructor (`mkMatchOld`), or the constructor indices of an enumeration, and the instance.
    fn derive_beq(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        self.plain_inductive(&ind, "BEq")?;
        let inst = self.derived_inst_name("BEq", &ind)?;
        let inst_str = self.m.st_ref().names.display(inst);
        let aux = {
            let n = self.m.n("beq");
            self.m.st().names.append(inst, n)
        };
        let aux_id = crate::pretty::names::to_string(&self.m.st_ref().names, aux);
        let def = if self.is_enum_type(ind.name) {
            let (x, y) = (Self::fresh_src(&inst_str, "x", 1), Self::fresh_src(&inst_str, "y", 1));
            format!("def {aux_id} ({x} {y} : {}) : _root_.Bool := {x}.ctorIdx == {y}.ctorIdx", self.src_name(ind.name)?)
        } else {
            if ind.ctors.len() >= 10 {
                return err("deriving BEq for a type of ten or more constructors (mkMatchNew) not supported yet");
            }
            let h = self.header("BEq", 2, &ind, &inst_str)?;
            let mut discrs: Vec<String> = h.args[ind.nparams..].to_vec();
            discrs.extend(h.targets.iter().cloned());
            let holes = |n: usize| vec!["_".to_string(); n];
            let mut alts = String::new();
            let mut k = 0;
            for &ctor in &ind.ctors.clone() {
                let fields = self.field_views(&ind, ctor, &inst_str, &mut k)?;
                let mut rhs: Option<String> = None;
                for f in fields.iter().rev() {
                    if f.dependent || f.prop {
                        continue;
                    }
                    let cmp = if f.recursive { format!("{aux_id} {} {}", f.a, f.b) } else { format!("{} == {}", f.a, f.b) };
                    rhs = Some(if f.used_later && !f.recursive {
                        let inner = rhs.unwrap_or_else(|| "true".into());
                        let h = Self::fresh_src(&inst_str, "h", k);
                        k += 1;
                        format!("if {h} : {} == {} then (by cases (_root_.LawfulBEq.eq_of_beq {h}); exact ({inner})) else false", f.a, f.b)
                    } else {
                        match rhs {
                            None => cmp,
                            Some(r) => format!("{cmp} && ({r})"),
                        }
                    });
                }
                let rhs = rhs.unwrap_or_else(|| "true".into());
                let c = self.src_name(ctor)?;
                let mut p1 = holes(ind.nparams);
                let mut p2 = holes(ind.nparams);
                for f in &fields {
                    p1.push(f.a.clone());
                    p2.push(if f.dependent { format!(".({})", f.a) } else { f.b.clone() });
                }
                let mut pats = holes(ind.nindices);
                pats.push(format!("@{c} {}", p1.join(" ")));
                pats.push(format!("@{c} {}", p2.join(" ")));
                alts.push_str(&format!("\n  | {} => {rhs}", pats.join(", ")));
            }
            let mut pats = holes(ind.nindices);
            pats.extend(["_".to_string(), "_".to_string()]);
            alts.push_str(&format!("\n  | {} => false", pats.join(", ")));
            format!("set_option match.ignoreUnusedAlts true in\ndef {aux_id}{} : _root_.Bool :=\n  match {} with{alts}", h.binders, discrs.join(", "))
        };
        self.effects.commands.push(def);
        let cmd = self.instance_cmd("BEq", &ind, inst, aux, true)?;
        self.effects.commands.push(cmd);
        Ok(())
    }
}

/// `e` with its first `n` binders implicit.
fn implicit_binders(st: &mut crate::env::Store, e: Expr, n: usize) -> Expr {
    if n == 0 {
        return e;
    }
    match st.get(e) {
        E::Pi(x, _, t, b) => {
            let b = implicit_binders(st, b, n - 1);
            st.pi(x, BI::Implicit, t, b)
        }
        E::Lam(x, _, t, b) => {
            let b = implicit_binders(st, b, n - 1);
            st.lam(x, BI::Implicit, t, b)
        }
        _ => e,
    }
}
