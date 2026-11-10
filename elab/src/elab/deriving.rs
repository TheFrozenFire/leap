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
                "DecidableEq" => self.derive_dec_eq(t)?,
                "Repr" => self.derive_repr(t)?,
                "Hashable" => self.derive_hashable(t)?,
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
        if self.structure_has_defaults(ind.name) {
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
    pub(super) fn occurs_or_in_type(&mut self, x: Expr, t: Expr) -> bool {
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

impl<C: Core> Elab<C> {
    /// Add `c`, a constant a handler builds as a term, as `addDecl` adds a definition of the file.
    pub(super) fn add_handler_const(&mut self, c: crate::env::Const) -> R<()> {
        let name = c.name;
        let thm = matches!(c.kind, crate::env::Kind::Thm { .. });
        let export = if !self.module_file || (!thm && self.scope.expose) { crate::modules::Exported::AsIs } else { crate::modules::Exported::Axiom };
        self.m.add_const(c, export);
        self.register_name_prefixes(name)?;
        let added = self.m.env().get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        Ok(())
    }

    /// Lean's `DecidableEq` handler (`mkDecEqInstance`): for an enumeration `T.ofNat`, `T.ofNat_ctorIdx` and an
    /// instance comparing constructor indices (`mkDecEqEnum`); otherwise the auxiliary function
    /// `instDecidableEqT.decEq` deciding constructor by constructor (`mkMatchOld`) and the instance.
    fn derive_dec_eq(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        if self.is_enum_type(t) {
            return self.dec_eq_enum(&ind);
        }
        self.plain_inductive(&ind, "DecidableEq")?;
        if ind.ctors.len() >= 10 {
            return err("deriving DecidableEq for a type of ten or more constructors (mkMatchNew) not supported yet");
        }
        if ind.nindices > 0 {
            return err("deriving DecidableEq for an indexed family (compatibleCtors) not supported yet");
        }
        let inst = self.derived_inst_name("DecidableEq", &ind)?;
        let inst_str = self.m.st_ref().names.display(inst);
        let aux = {
            let n = self.m.n("decEq");
            self.m.st().names.append(inst, n)
        };
        let aux_id = crate::pretty::names::to_string(&self.m.st_ref().names, aux);
        let h = self.header("DecidableEq", 2, &ind, &inst_str)?;
        let is_true = "_root_.Decidable.isTrue";
        let is_false = "_root_.Decidable.isFalse";
        let mut alts = String::new();
        let mut k = 0;
        let ctors = ind.ctors.clone();
        for &c1 in &ctors {
            for &c2 in &ctors {
                if c1 != c2 {
                    let hh = Self::fresh_src(&inst_str, "h", { k += 1; k });
                    alts.push_str(&format!("\n  | {} .., {} .. => {is_false} (by intro {hh}; injection {hh})", self.src_name(c1)?, self.src_name(c2)?));
                    continue;
                }
                let fields = self.field_views(&ind, c1, &inst_str, &mut k)?;
                let mut p1 = vec!["_".to_string(); ind.nparams];
                let mut p2 = p1.clone();
                let mut todo = Vec::new();
                for f in &fields {
                    p1.push(f.a.clone());
                    if f.dependent {
                        p2.push(format!(".({})", f.a));
                    } else {
                        p2.push(f.b.clone());
                        todo.push(f);
                    }
                }
                // `mkSameCtorRhs`, from the last field in.
                let mut rhs = format!("{is_true} _root_.rfl");
                for f in todo.iter().rev() {
                    k += 1;
                    let (hh, n) = (Self::fresh_src(&inst_str, "h", k), Self::fresh_src(&inst_str, "n", k));
                    let mut r = if f.prop {
                        format!("have {hh} : @{} = @{} := _root_.rfl; (by subst {hh}; exact ({rhs}))", f.a, f.b)
                    } else {
                        format!("if {hh} : @{} = @{} then (by subst {hh}; exact ({rhs})) else {is_false} (by intro {n}; injection {n}; apply {hh} _; assumption)", f.a, f.b)
                    };
                    if f.recursive {
                        let i = Self::fresh_src(&inst_str, "inst", k);
                        r = format!("let {i} := {aux_id} @{} @{}; {r}", f.a, f.b);
                    }
                    rhs = r;
                }
                let c = self.src_name(c1)?;
                alts.push_str(&format!("\n  | @{c} {}, @{c} {} => {rhs}", p1.join(" "), p2.join(" ")));
            }
        }
        let rec = matches!(self.m.find(t).map(|c| &c.kind), Some(crate::env::Kind::Induct { is_rec: true, .. }));
        let term = if rec { format!("\ntermination_by structural {}", h.targets[0]) } else { String::new() };
        let def = format!(
            "def {aux_id}{} : _root_.Decidable ({} = {}) :=\n  match {} with{alts}{term}",
            h.binders, h.targets[0], h.targets[1], h.targets.join(", ")
        );
        self.effects.commands.push(def);
        let cmd = self.instance_cmd("DecidableEq", &ind, inst, aux, false)?;
        self.effects.commands.push(cmd);
        Ok(())
    }

    /// `mkDecEqEnum`: `T.ofNat` (`mkEnumOfNat`, a binary search on the constructor index), the theorem
    /// `T.ofNat_ctorIdx` (`mkEnumOfNatThm`), and the instance.
    fn dec_eq_enum(&mut self, ind: &Induct) -> R<()> {
        let st = self.m.st();
        let us: Vec<_> = ind.lparams.iter().map(|&p| st.lv.param(p)).collect();
        let enum_ty = st.cnst(ind.name, &us);
        let nat = self.m.n("Nat");
        let nat_ty = self.m.st().cnst(nat, &[]);
        let ctors: Vec<Expr> = ind.ctors.iter().map(|&c| self.m.st().cnst(c, &us)).collect();
        // `mkNatLookupTable`.
        let u = self.m.get_level(enum_ty)?;
        let cond = self.m.n("cond");
        let ble = self.m.n("Nat.ble");
        let lctx = self.m.lctx();
        let nn = self.m.n("n");
        let n = self.m.push_local(nn, nat_ty, None, BI::Default, false);
        fn go<C: Core>(e: &mut Elab<C>, n: Expr, ty: Expr, u: crate::level::Level, cond: Name, ble: Name, es: &[Expr], start: usize, stop: usize) -> Expr {
            if start + 1 == stop {
                return es[start];
            }
            let mid = (start + stop) / 2;
            let low = go(e, n, ty, u, cond, ble, es, start, mid);
            let high = go(e, n, ty, u, cond, ble, es, mid, stop);
            let st = e.m.st();
            let c = st.cnst(cond, &[u]);
            let b = st.cnst(ble, &[]);
            let k = st.nat_lit((mid - 1) as u64);
            let test = st.apps(b, &[n, k]);
            st.apps(c, &[ty, test, low, high])
        }
        let body = go(self, n, enum_ty, u, cond, ble, &ctors, 0, ctors.len());
        let value = self.m.mk_lambda(&[n], body)?;
        self.m.set_lctx(lctx);
        let of_nat = self.m.st().names.str(ind.name, "ofNat");
        let ty = self.m.st().pi(Name::ANON, BI::Default, nat_ty, enum_ty);
        self.add_handler_const(crate::env::Const { name: of_nat, lparams: ind.lparams.clone(), ty, kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev }, unsafe_: false })?;
        // `mkEnumOfNatThm`: `∀ x, T.ofNat (T.ctorIdx x) = x := fun x => T.casesOn x rfl …`.
        let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
        let ci = self.m.st().cnst(ctor_idx, &us);
        let on = self.m.st().cnst(of_nat, &us);
        let eq = self.m.n("Eq");
        let refl = self.m.n("Eq.refl");
        let eq_c = self.m.st().cnst(eq, &[u]);
        let refl_c = self.m.st().cnst(refl, &[u]);
        let xn = self.m.n("x");
        let x = self.m.push_local(xn, enum_ty, None, BI::Default, false);
        let cx = self.m.st().app(ci, x);
        let ocx = self.m.st().app(on, cx);
        let result = self.m.st().apps(eq_c, &[enum_ty, ocx, x]);
        let motive = self.m.mk_lambda(&[x], result)?;
        let cases = self.m.st().names.str(ind.name, "casesOn");
        let zero = crate::level::LevelStore::ZERO;
        let mut cl = vec![zero];
        cl.extend(us.iter().copied());
        let cases_c = self.m.st().cnst(cases, &cl);
        let mut value = self.m.st().apps(cases_c, &[motive, x]);
        for &c in &ctors {
            let r = self.m.st().apps(refl_c, &[enum_ty, c]);
            value = self.m.st().app(value, r);
        }
        let value = self.m.mk_lambda(&[x], value)?;
        let ty = self.m.mk_forall(&[x], result)?;
        self.m.set_lctx(lctx);
        let thm = self.m.st().names.str(ind.name, "ofNat_ctorIdx");
        self.add_handler_const(crate::env::Const { name: thm, lparams: ind.lparams.clone(), ty, kind: crate::env::Kind::Thm { value }, unsafe_: false })?;
        let inst_str = format!("{}.decEqEnum", self.m.st_ref().names.display(ind.name));
        let f = |b: &str| Self::fresh_src(&inst_str, b, 1);
        let (x, y, h, aux, h2) = (f("x"), f("y"), f("h"), f("aux"), Self::fresh_src(&inst_str, "h", 2));
        let (t, of_nat_s, thm_s) = (self.src_name(ind.name)?, self.src_name(of_nat)?, self.src_name(thm)?);
        let cmd = format!(
            "instance : _root_.DecidableEq {t} :=\n  fun {x} {y} =>\n    if {h} : {x}.ctorIdx = {y}.ctorIdx then\n      _root_.Decidable.isTrue (by first | (have {aux} := _root_.congrArg {of_nat_s} {h}; rw [{thm_s}, {thm_s}] at {aux}; assumption) | rfl)\n    else\n      _root_.Decidable.isFalse fun {h2} => by subst {h2}; contradiction"
        );
        self.effects.commands.push(cmd);
        Ok(())
    }
}

impl<C: Core> Elab<C> {
    /// A Lean string literal of `s`.
    fn lean_str_lit(s: &str) -> String {
        let mut out = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    /// `getStructureFields`: the fields of structure `t`, also when its command's records are still pending (a
    /// `deriving` clause runs in the command); none when `t` is no structure.
    fn structure_fields(&mut self, t: Name) -> Option<Vec<Name>> {
        if let Some(si) = self.m.info().structures.get(&t) {
            return Some(si.field_names.clone());
        }
        let tj = crate::run::name_json(&self.m.st_ref().names, t);
        let rec = self.new_entries.iter().find(|r| r.get("structure") == Some(&tj))?.clone();
        let names = &mut self.m.st().names;
        Some(rec["fieldNames"].as_array()?.iter().map(|f| crate::info::name(names, f)).collect())
    }

    /// Whether structure `t` has a field with a default value, also when its command's records are still pending.
    fn structure_has_defaults(&self, t: Name) -> bool {
        if let Some(si) = self.m.info().structures.get(&t) {
            return si.fields.iter().any(|f| f.default.is_some());
        }
        let tj = crate::run::name_json(&self.m.st_ref().names, t);
        self.new_entries.iter().filter(|r| r.get("structure") == Some(&tj)).any(|r| {
            r["fields"].as_array().is_some_and(|fs| fs.iter().any(|f| !f["default"].is_null() || !f["inheritedDefault"].is_null()))
        })
    }

    /// Whether `x` is a type or a proof (`isType x <||> isProof x`).
    fn type_or_proof(&mut self, x: Expr) -> bool {
        self.m.is_type(x) || self.m.is_proof(x)
    }

    /// Lean's `Repr` handler (`mkReprInstanceHandler`): `@[no_expose] def instReprT.repr … (prec : Nat) : Format`,
    /// a structure's fields in braces (`mkBodyForStruct`) or a constructor application per constructor
    /// (`mkBodyForInduct`), and the instance.
    fn derive_repr(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        self.plain_inductive(&ind, "Repr")?;
        let inst = self.derived_inst_name("Repr", &ind)?;
        let inst_str = self.m.st_ref().names.display(inst);
        let aux = {
            let n = self.m.n("repr");
            self.m.st().names.append(inst, n)
        };
        let aux_id = crate::pretty::names::to_string(&self.m.st_ref().names, aux);
        let h = self.header("Repr", 1, &ind, &inst_str)?;
        let prec = Self::fresh_src(&inst_str, "prec", 1);
        let fmt = "_root_.Std.Format";
        let target = &h.targets[0];
        let body = if let Some(field_names) = self.structure_fields(t) {
            let ctor = self.m.find(ind.ctors[0]).cloned().ok_or_else(|| Ex::Error("unknown constructor".into()))?;
            let lctx = self.m.lctx();
            let (xs, _) = self.m.forall_telescope_reducing(ctor.ty);
            if xs.len() != ind.nparams + field_names.len() {
                self.m.set_lctx(lctx);
                return err("'deriving Repr' failed, unexpected number of fields in structure");
            }
            let mut fields = format!("{fmt}.nil");
            for (i, &f) in field_names.iter().enumerate() {
                let fname = self.m.st_ref().names.display(f);
                let lit = Self::lean_str_lit(&fname);
                if i != 0 {
                    fields = format!("({fields}) ++ \",\" ++ {fmt}.line");
                }
                let x = xs[ind.nparams + i];
                if self.type_or_proof(x) {
                    fields = format!("({fields}) ++ {lit} ++ \" := \" ++ \"_\"");
                } else {
                    let indent = fname.chars().count() + 4;
                    let fid = crate::pretty::names::to_string(&self.m.st_ref().names, f);
                    fields = format!("({fields}) ++ {lit} ++ \" := \" ++ ({fmt}.group ({fmt}.nest {indent} (_root_.repr ({target}.{fid}))))");
                }
            }
            self.m.set_lctx(lctx);
            format!("{fmt}.bracket \"{{ \" ({fields}) \" }}\"")
        } else {
            let mut discrs: Vec<String> = h.args[ind.nparams..].to_vec();
            discrs.push(target.clone());
            let mut alts = String::new();
            let mut k = 0;
            for &ctor in &ind.ctors.clone() {
                let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::Error("unknown constructor".into()))?;
                let lctx = self.m.lctx();
                let (xs, _) = self.m.forall_telescope_reducing(c.ty);
                let cname = crate::pretty::names::to_string(&self.m.st_ref().names, ctor);
                let mut rhs = format!("{fmt}.text {}", Self::lean_str_lit(&cname));
                let mut args = Vec::new();
                for (i, &x) in xs.iter().enumerate() {
                    let a = if i < ind.nparams {
                        h.args[i].clone()
                    } else {
                        k += 1;
                        Self::fresh_src(&inst_str, "a", k)
                    };
                    args.push(if i < ind.nparams { "_".to_string() } else { a.clone() });
                    let xi = match self.m.st_ref().get(x) {
                        E::FVar(i) => i,
                        _ => unreachable!("a telescope's local"),
                    };
                    if self.m.fdecl(xi).bi == BI::Default {
                        let xt = self.m.infer(x)?;
                        rhs = if self.m.st_ref().head_const(xt) == Some(t) {
                            format!("({rhs}) ++ {fmt}.line ++ {aux_id} {a} 1024")
                        } else if self.type_or_proof(x) {
                            format!("({rhs}) ++ {fmt}.line ++ \"_\"")
                        } else {
                            format!("({rhs}) ++ {fmt}.line ++ _root_.reprArg {a}")
                        };
                    }
                }
                self.m.set_lctx(lctx);
                let mut pats = vec!["_".to_string(); ind.nindices];
                pats.push(format!("@{} {}", self.src_name(ctor)?, args.join(" ")));
                alts.push_str(&format!(
                    "\n  | {} => _root_.Repr.addAppParen ({fmt}.group ({fmt}.nest (if {prec} >= 1024 then 1 else 2) ({rhs}))) {prec}",
                    pats.join(", ")
                ));
            }
            format!("match {} with{alts}", discrs.join(", "))
        };
        let def = format!("@[no_expose] def {aux_id}{} ({prec} : _root_.Nat) : {fmt} :=\n  {body}", h.binders);
        self.effects.commands.push(def);
        let cmd = self.instance_cmd("Repr", &ind, inst, aux, true)?;
        self.effects.commands.push(cmd);
        Ok(())
    }

    /// Lean's `Hashable` handler (`mkHashableHandler`): `@[no_expose] def instHashableT.hash … : UInt64` mixing each
    /// constructor's index with its fields' hashes, and the instance.
    fn derive_hashable(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        self.plain_inductive(&ind, "Hashable")?;
        let inst = self.derived_inst_name("Hashable", &ind)?;
        let inst_str = self.m.st_ref().names.display(inst);
        let aux = {
            let n = self.m.n("hash");
            self.m.st().names.append(inst, n)
        };
        let aux_id = crate::pretty::names::to_string(&self.m.st_ref().names, aux);
        let h = self.header("Hashable", 1, &ind, &inst_str)?;
        let mut discrs: Vec<String> = h.args[ind.nparams..].to_vec();
        discrs.push(h.targets[0].clone());
        let mut alts = String::new();
        let mut k = 0;
        for (idx, &ctor) in ind.ctors.clone().iter().enumerate() {
            let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::Error("unknown constructor".into()))?;
            let lctx = self.m.lctx();
            let (xs, _) = self.m.forall_telescope_reducing(c.ty);
            let mut rhs = idx.to_string();
            let mut args = vec!["_".to_string(); ind.nparams];
            for &x in &xs[ind.nparams..] {
                k += 1;
                let a = Self::fresh_src(&inst_str, "a", k);
                args.push(a.clone());
                let xt = self.m.infer(x)?;
                let xt = self.m.whnf(xt);
                rhs = if self.m.st_ref().head_const(xt) == Some(t) {
                    format!("_root_.mixHash ({rhs}) ({aux_id} {a})")
                } else {
                    format!("_root_.mixHash ({rhs}) (_root_.Hashable.hash {a})")
                };
            }
            self.m.set_lctx(lctx);
            let mut pats = vec!["_".to_string(); ind.nindices];
            pats.push(format!("@{} {}", self.src_name(ctor)?, args.join(" ")));
            alts.push_str(&format!("\n  | {} => {rhs}", pats.join(", ")));
        }
        let def = format!("@[no_expose] def {aux_id}{} : _root_.UInt64 :=\n  match {} with{alts}", h.binders, discrs.join(", "));
        self.effects.commands.push(def);
        let cmd = self.instance_cmd("Hashable", &ind, inst, aux, true)?;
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
