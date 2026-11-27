//! Lean's `ext` attribute in a file build: its `extExtension` entry (the discrimination tree keys of
//! the type its equation is about, priority) as the elaboration-data record stock writes (`TermElab.lean meta`),
//! the `ext` theorem for a structure (`realizeExtTheorem`), and its `ext_iff` theorem (`realizeExtIffTheorem`).
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ctx, Ex, MKind, R, Transparency, err};
use crate::name::{Name, Part};
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// The `ext` attribute `inst` (`ext (iff := false)? (flat := false)? prio?`) on the constant `decl` (hook in
    /// `apply_attr`).
    pub(super) fn ext_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let attr = inst.arg(1);
        let iff = attr.arg(1).nargs() == 0;
        let flat = attr.arg(2).nargs() == 0;
        let decl = if self.m.info().structures.contains_key(&decl) {
            self.realize_structure_ext(decl, flat)?
        } else if !flat {
            return err("Unexpected `flat` configuration on `[ext]` theorem");
        } else {
            decl
        };
        let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| Ex::Error("unknown constant".into()))?;
        // Validate it and take the keys of the equation's type (at default transparency, as Lean's `withDefault`).
        let s = self.m.save();
        self.m.enter_depth();
        let r = (|| {
            let mut t = ty;
            loop {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    t = self.m.with_transparency(Transparency::Default, |m| m.whnf(t))?;
                }
                let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
                let x = self.m.new_mvar(d, crate::meta::MKind::Natural);
                t = self.m.st().instantiate1(b, x);
            }
            let eq = self.m.k().eq;
            let (f, args) = self.m.st_ref().app_args(t);
            let is_mvar = |m: &Self, e: Expr| matches!(m.m.st_ref().get(e), E::MVar(_));
            if self.m.st_ref().const_name(f) != Some(eq) || args.len() != 3 || !is_mvar(self, args[1]) || !is_mvar(self, args[2]) {
                return err("`[ext]` attribute only applies to structures and to theorems proving `x = y` where `x` and `y` are variables");
            }
            self.m.with_transparency(Transparency::Reducible, |m| m.dt_path(args[0]))
        })();
        self.m.exit_depth();
        self.m.restore(s);
        let keys = r?;
        // `evalPrio (prio.getD (← `(prio| default)))`: `default` is a macro too.
        let prio = if attr.arg(3).nargs() > 0 {
            attr.arg(3).arg(0)
        } else {
            Syntax::node(self.m.n("prioDefault"), vec![Syntax::atom("default")])
        };
        let prio = self.priority(&prio)?;
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let rec = crate::record::Record::Ext { name: decl, priority: prio, keys: keys.iter().map(|&k| self.key_string(k)).collect::<R<_>>()?, scope };
        // `extExtension.add entry kind`: a local theorem is the scope's until it ends, in Lean's environment too;
        // the others are the module's record.
        // `addEntry` takes the theorem out of the erased ones of the states it adds to: a local entry the scope's, a
        // scoped one those of the scopes where its namespace is active, a global one every scope's.
        let (ns, layer) = (self.scope.ns, self.m.local_entry_layer());
        let unerase = |s: &mut super::Scope| if s.ext_erased(decl) { s.ext_erasures.push((decl, false), layer) };
        match kind {
            AttrKind::Local => unerase(&mut self.scope),
            AttrKind::Scoped => {
                for s in self.scopes.iter_mut().map(|o| &mut o.saved).chain([&mut self.scope]) {
                    if s.active.contains(&ns) { unerase(s); }
                }
            }
            AttrKind::Global => {
                for s in self.scopes.iter_mut().map(|o| &mut o.saved).chain([&mut self.scope]) {
                    unerase(s);
                }
            }
        }
        if kind == AttrKind::Local {
            self.scope.local_ext.push(crate::info::ExtEntry { name: decl, prio, keys, scope: None }, layer);
            self.lean_meta_local_entry(&rec, "Leap.addLocalExtEntry")?;
        } else {
            self.pend_entry(rec);
        }
        if iff {
            self.realize_ext_iff(decl)?;
        }
        Ok(())
    }

    /// The ext attribute's `erase` (`ExtTheorems.erase`): a theorem in force erased from the scope's state, here and in
    /// Lean's environment.
    pub(super) fn erase_ext(&mut self, decl: Name, ident: &Syntax) -> R<()> {
        let active = &self.scope.active;
        let in_force = !self.scope.ext_erased(decl)
            && (self.m.info().ext_theorems.iter().any(|e| e.name == decl && e.scope.is_none_or(|ns| active.contains(&ns)))
                || self.scope.local_ext.iter().any(|e| e.name == decl));
        if !in_force {
            return self.throw_msg(crate::md![
                "Cannot erase `[ext]` attribute from `", crate::meta::msg_data::MsgData::ConstName(decl), "`: It does not have this attribute",
            ]);
        }
        let layer = self.m.local_entry_layer();
        self.scope.ext_erasures.push((decl, true), layer);
        if self.in_file {
            let attr = self.m.n("ext");
            self.lean_meta_erase_attribute(decl, attr, ident)?;
        }
        Ok(())
    }

    /// `realizeExtTheorem`: structure equality follows from equality of its data fields.
    fn realize_structure_ext(&mut self, structure: Name, flat: bool) -> R<Name> {
        let name = self.m.st().names.str(structure, "ext");
        if self.m.find(name).is_some() {
            return Ok(name);
        }
        let c = self.m.find(structure).cloned().ok_or_else(|| Ex::Error("unknown structure".into()))?;
        let lctx = self.m.lctx();
        let exporting = self.exporting();
        self.m.set_lctx(Ctx(0));
        let result: R<(Expr, Expr)> = (|| {
            let mut params = Vec::new();
            let mut t = c.ty;
            while let E::Pi(n, _, d, b) = self.m.st_ref().get(t) {
                let p = self.m.push_local(n, d, None, BI::Implicit, false);
                params.push(p);
                t = self.m.st().instantiate1(b, p);
            }
            let num_params = params.len();
            let us: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let head = self.m.st().cnst(structure, &us);
            let struct_ty = self.m.st().apps(head, &params);
            let xn = self.m.n("x");
            let yn = self.m.n("y");
            let x = self.m.push_local(xn, struct_ty, None, BI::Implicit, false);
            let y = self.m.push_local(yn, struct_ty, None, BI::Implicit, false);
            let fields = if flat { self.flat_fields(structure) } else { self.m.info().structures[&structure].field_names.clone() };
            let mut hyps = Vec::new();
            for f in fields {
                let lhs = self.mk_projection(x, f)?;
                if !self.m.is_proof(lhs)? {
                    let rhs = self.mk_projection(y, f)?;
                    hyps.push((f, self.mk_eq_heq(lhs, rhs)?));
                }
            }
            let mut t = self.mk_eq(x, y)?;
            for &(n, h) in hyps.iter().rev() {
                t = self.m.st().pi(n, BI::Default, h, t);
            }
            params.extend([x, y]);
            let ty = self.m.mk_forall(&params, t)?;
            self.m.set_lctx(Ctx(0));
            self.set_exporting(false);
            let value = self.with_aux_name_base(name, |me| me.prove_structure_ext(ty, num_params, hyps.len()))?;
            Ok((ty, value))
        })();
        self.m.set_lctx(lctx);
        self.set_exporting(exporting);
        let result = result.and_then(|(ty, value)| {
            let exported = if self.m.st_ref().names.is_private(name) {
                crate::modules::Exported::Absent
            } else {
                crate::modules::Exported::AsIs
            };
            self.add_derived(crate::env::Const { name, lparams: c.lparams, ty, kind: crate::env::Kind::Thm { value, all: crate::env::Block::Alone }, unsafe_: false }, exported, &["protected"])?;
            let reference = self.get_ref().clone();
            self.add_declaration_ranges(name, &reference, &Syntax::missing());
            Ok(name)
        });
        match result {
            Err(Ex::Error(e)) => {
                use crate::meta::msg_data::MsgData;
                self.throw_msg(crate::md![
                    "Failed to generate an `ext` theorem for `", MsgData::ConstName(structure), "`: ", MsgData::Captured(e),
                ])
            }
            result => result,
        }
    }

    /// Introduce both structures as `{..}` patterns, then substitute the equations between their fields.
    fn prove_structure_ext(&mut self, ty: Expr, num_params: usize, num_hyps: usize) -> R<Expr> {
        let proof = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let (_, g) = self.intro_n(self.mvar_id(proof), num_params, &[], false, true)?;
        let null = self.k.null;
        let fields = self.m.n("Lean.Parser.Term.structInstFields");
        let ellipsis = self.m.n("Lean.Parser.Term.optEllipsis");
        let empty = Syntax::node(null, Vec::new());
        let pattern = Syntax::node(self.k.struct_inst, vec![
            Syntax::atom("{"),
            empty.clone(),
            Syntax::node(fields, vec![empty.clone()]),
            Syntax::node(ellipsis, vec![Syntax::node(null, vec![Syntax::atom("..")])]),
            empty,
            Syntax::atom("}"),
        ]);
        let args = Syntax::node(null, vec![pattern.clone(), pattern]);
        let before = self.aux_decls.len();
        let mut goals = vec![g];
        let intro = Syntax::node(self.k.tactic_intro, vec![Syntax::atom("intro"), args]);
        self.tac_intro(&intro, &mut goals)?;
        for g in goals {
            let (_, g) = self.intro_n(g, num_hyps, &[], false, true)?;
            if let Some(g) = self.subst_eqs(g)? {
                self.tac_rfl(&mut vec![g])?;
            }
        }
        let value = self.m.instantiate_mvars(proof);
        if self.m.st_ref().ex.has_any_mvar(value) {
            return err("Synthesized `ext` proof contains metavariables");
        }
        self.commit_aux_since(before)?;
        Ok(value)
    }

    /// `realizeExtIffTheorem`: `x = y ↔ h₁ ∧ … ∧ hₙ` (`mkExtIffType`) under `extName_iff`, unless it exists, proved
    /// forward along `x = y` by `rfl` or `simp` on each hypothesis and backward by the ext theorem.
    fn realize_ext_iff(&mut self, ext: Name) -> R<()> {
        let name = match self.m.st_ref().names.part(ext) {
            Part::Str(s) => {
                let s = format!("{}_iff", self.m.st_ref().names.sym_str(s));
                let p = self.m.st_ref().names.prefix(ext);
                self.m.st().names.str(p, &s)
            }
            Part::Num(_) => self.m.st().names.str(ext, "ext_iff"),
        };
        if self.m.find(name).is_some() {
            return Ok(());
        }
        let c = self.m.find(ext).cloned().ok_or_else(|| Ex::Error("unknown constant".into()))?;
        let lctx = self.m.lctx();
        let r = self.ext_iff_decl(&c);
        self.m.set_lctx(lctx);
        let (ty, value) = match r {
            Err(Ex::Error(e)) => {
                use crate::meta::msg_data::MsgData;
                return self.throw_msg(crate::md![
                    "Failed to generate an `ext_iff` theorem from `", MsgData::ConstName(ext), "`: ", MsgData::Captured(e),
                    MsgData::Hint("Try `@[ext (iff := false)]` to prevent generating an `ext_iff` theorem.".into()),
                ]);
            }
            r => r?,
        };
        self.add_handler_const(crate::env::Const { name, lparams: c.lparams.clone(), ty, kind: crate::env::Kind::Thm { value, all: crate::env::Block::Alone }, unsafe_: false })?;
        if !self.m.st_ref().names.prefix(name).is_anon() {
            self.pend_entry(crate::record::Record::Tag(crate::record::Tag::Protected, name));
        }
        let reference = self.get_ref().clone();
        self.add_declaration_ranges(name, &reference, &Syntax::missing());
        Ok(())
    }

    /// `mkExtIffType` and the proof of its statement.
    fn ext_iff_decl(&mut self, c: &crate::env::Const) -> R<(Expr, Expr)> {
        use crate::meta::msg_data::MsgData;
        let (args, ty) = self.m.forall_telescope_reducing(c.ty)?;
        let eq = self.m.k().eq;
        let (f, eargs) = self.m.st_ref().app_args(ty);
        let not_eq = |me: &mut Self| me.throw_msg(crate::md![
            "Expected a theorem proving a proposition of the form `x = y`, but `", MsgData::ConstName(c.name), "` proves",
            MsgData::indent_d(ty),
        ]);
        if self.m.st_ref().const_name(f) != Some(eq) || eargs.len() != 3 {
            return not_eq(self);
        }
        let (x, y) = (eargs[1], eargs[2]);
        let (Some(xi), Some(yi)) = (args.iter().position(|&a| a == x), args.iter().position(|&a| a == y)) else {
            return not_eq(self);
        };
        if xi + 1 != yi {
            return self.throw_msg(crate::md!["Expected `", x, "` and `", y, "` to be consecutive arguments"]);
        }
        let start = yi + 1;
        let hyps: Vec<Expr> = args[start..].to_vec();
        let mut hyp_tys = Vec::new();
        for &h in &hyps {
            hyp_tys.push(self.m.infer(h)?);
        }
        // `collectFVars` of the hypotheses' types.
        let hyp_ids: Vec<u32> = hyps.iter().map(|&h| self.m.fvar_id(h)).collect();
        let mut used = rustc_hash::FxHashSet::default();
        for &t in &hyp_tys {
            for v in self.fvars_of(t) {
                used.insert(v);
            }
        }
        for (&h, &id) in hyps.iter().zip(&hyp_ids) {
            if !self.m.is_proof(h)? {
                return self.throw_msg(crate::md![
                    "Argument `", h, "` is not a proof, but all arguments after `", x, "` and `", y, "` must be proofs",
                ]);
            }
            if used.contains(&id) {
                return self.throw_msg(crate::md![
                    "Argument `", h, "` is depended upon by a subsequent argument, which is not supported for arguments after `", x,
                    "` and `", y, "`",
                ]);
            }
        }
        let and = self.m.n("And");
        let true_c = self.m.n("True");
        let iff_c = self.m.n("Iff");
        // `mkAndN`.
        let conj = match hyp_tys.split_last() {
            None => self.m.st().cnst(true_c, &[]),
            Some((&last, init)) => {
                let a = self.m.st().cnst(and, &[]);
                init.iter().rev().fold(last, |acc, &t| self.m.st().apps(a, &[t, acc]))
            }
        };
        let iff = self.m.st().cnst(iff_c, &[]);
        let body = self.m.st().apps(iff, &[ty, conj]);
        let lead = &args[..start];
        let full = self.m.mk_forall(lead, body)?;
        // Everything implicit except instance implicits.
        let full = self.implicit_but_inst(full, lead.len());
        // The proof: `Iff.intro (fun h => h ▸ ⟨refl…⟩) (fun c => ext … x y c.1 … )`.
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, ty, None, BI::Default, false);
        // The conjunction with `y` replaced by `x` (`cases h`), proved part by part, transported along `h`.
        let alpha = eargs[0];
        let lvl = self.m.get_level(alpha)?;
        let motive = self.m.mk_lambda(&[y], conj)?;
        let mx = self.m.st().app(motive, x);
        let conj_x = self.m.st().head_beta(mx);
        // `realizeExtIffTheorem` elaborates the proof `withoutExporting`.
        let refl = self.with_exporting(false, |me| me.prove_ext_iff_converse(conj_x))?;
        let ndrec = self.m.n("Eq.ndrec");
        let ndrec = self.m.st().cnst(ndrec, &[crate::level::LevelStore::ZERO, lvl]);
        let fwd_body = self.m.st().apps(ndrec, &[alpha, x, motive, refl, y, h]);
        let fwd = self.m.mk_lambda(&[h], fwd_body)?;
        let cn = self.m.n("c");
        let cv = self.m.push_local(cn, conj, None, BI::Default, false);
        let mut parts = Vec::new();
        let mut rest = cv;
        for i in 0..hyps.len() {
            if i + 1 == hyps.len() {
                parts.push(rest);
            } else {
                parts.push(self.m.st().mk(E::Proj(and, 0, rest)));
                rest = self.m.st().mk(E::Proj(and, 1, rest));
            }
        }
        let us: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let ext_c = self.m.st().cnst(c.name, &us);
        let mut app = self.m.st().apps(ext_c, lead);
        app = self.m.st().apps(app, &parts);
        let bwd = self.m.mk_lambda(&[cv], app)?;
        let intro = self.m.n("Iff.intro");
        let intro = self.m.st().cnst(intro, &[]);
        let pf = self.m.st().apps(intro, &[ty, conj, fwd, bwd]);
        let pf = self.m.mk_lambda(lead, pf)?;
        let pf = self.implicit_but_inst(pf, lead.len());
        Ok((full, pf))
    }

    /// The converse of an ext theorem for the conjunction `t` (its hypotheses with `y` replaced by `x`), as
    /// `realizeExtIffTheorem`'s `and_intros <;> (intros; first | rfl | simp | fail "…")` proves it: `t` split by
    /// `refine And.intro ?_ ?_` wherever it unfolds to a conjunction, each part by `rfl`, else by `simp`.
    fn prove_ext_iff_converse(&mut self, t: Expr) -> R<Expr> {
        let and = self.m.n("And");
        let whnf = self.m.whnf(t)?;
        let (f, args) = self.m.st_ref().app_args(whnf);
        if self.m.st_ref().const_name(f) == Some(and) && args.len() == 2 {
            let (a, b) = (self.prove_ext_iff_converse(args[0])?, self.prove_ext_iff_converse(args[1])?);
            let intro = self.m.n("And.intro");
            let intro = self.m.st().cnst(intro, &[]);
            return Ok(self.m.st().apps(intro, &[args[0], args[1], a, b]));
        }
        let proof = self.m.new_mvar(t, MKind::SyntheticOpaque);
        let g = self.intros(self.mvar_id(proof))?;
        let mut goals = vec![g];
        let rfl = self.backtracking(&mut goals, |me, gs| me.tac_rfl(gs));
        if rfl.is_err() {
            let none = Syntax::node(self.k.null, Vec::new());
            let simp = Syntax::node(self.k.tactic_simp, vec![Syntax::atom("simp"), none.clone(), none.clone(), none.clone(), none.clone(), none]);
            if self.backtracking(&mut goals, |me, gs| me.tac_simp(&simp, gs)).is_err() {
                return err("Failed to prove converse of ext theorem");
            }
        }
        if !goals.is_empty() {
            return err("unsolved goals");
        }
        Ok(self.m.instantiate_mvars(proof))
    }

    /// `e` with its first `n` binders implicit unless they are instance implicit (`withNewBinderInfos`).
    fn implicit_but_inst(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        let st = self.m.st();
        match st.get(e) {
            E::Pi(x, bi, t, b) => {
                let b = self.implicit_but_inst(b, n - 1);
                let bi = if matches!(bi, BI::Default | BI::StrictImplicit) { BI::Implicit } else { bi };
                self.m.st().pi(x, bi, t, b)
            }
            E::Lam(x, bi, t, b) => {
                let b = self.implicit_but_inst(b, n - 1);
                let bi = if matches!(bi, BI::Default | BI::StrictImplicit) { BI::Implicit } else { bi };
                self.m.st().lam(x, bi, t, b)
            }
            _ => e,
        }
    }
}
