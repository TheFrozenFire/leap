//! Tactic blocks (Lean's `Elab/Tactic`): `by` inside terms, the goal list, and the basic tactics.
//!
//! A `by` block is a synthetic opaque metavariable whose tactic code runs when the synthesis loop
//! has nothing else left to do, as in Lean's `synthesizeSyntheticMVars`. Running it is Lean's
//! `Tactic.run`: the goal list starts as that metavariable, the tactics assign goals and replace
//! them with new ones, and goals left unsolved are an error.
use super::{Elab, Postpone, SynthKind};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use crate::meta::msg_data::MsgData;

/// The goals of a tactic block, the main goal first.
pub type Goals = Vec<u32>;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum ApplyNewGoals {
    #[default]
    NonDependentFirst,
    NonDependentOnly,
    All,
}

#[derive(Clone, Copy)]
pub(super) struct ApplyConfig {
    pub new_goals: ApplyNewGoals,
    pub synth_assigned_instances: bool,
    pub allow_synth_failures: bool,
    pub approx: bool,
}

impl Default for ApplyConfig {
    fn default() -> Self {
        Self { new_goals: ApplyNewGoals::NonDependentFirst, synth_assigned_instances: true, allow_synth_failures: false, approx: true }
    }
}

/// Lean's `TacticMVarKind`: what a `by` block's metavariable stands for.
#[derive(Clone, Copy, Debug)]
pub enum TacticKind {
    Term,
    /// The default of the application argument named so.
    AutoParam(Name),
    /// The default of a structure instance's field: the field and the structure.
    FieldAutoParam(Name, Name),
}

impl<C: Core> Elab<C> {
    /// `by tac` (`elabByTactic`): a metavariable of the expected type, solved by the tactic block later.
    pub fn elab_by(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let Some(et) = expected else {
            self.try_postpone()?;
            return err("invalid 'by' tactic, expected type has not been provided");
        };
        // A proof leaving the exporting context waits for a goal without metavariables, which could otherwise carry
        // private data back into it.
        let delay_on_mvars = self.module_file && self.exporting() && !self.m.opts().proofs_in_public;
        self.mk_tactic_mvar(stx, et, TacticKind::Term, delay_on_mvars)
    }

    /// Lean's `mkTacticMVar`: a metavariable of type `ty` solved by the `by` block `stx` later.
    pub(super) fn mk_tactic_mvar(&mut self, stx: &Syntax, ty: Expr, kind: TacticKind, delay_on_mvars: bool) -> R<Expr> {
        if self.scope_option("debug.byAsSorry").as_deref() == Some("true") && self.m.is_prop(ty) {
            return self.with_ref(stx, |me| me.mk_labeled_sorry(ty, false, true));
        }
        let mv = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let id = self.mvar_id(mv);
        self.register(id, SynthKind::Tactic { stx: stx.clone(), lctx: self.m.lctx(), context: std::rc::Rc::new(self.save_term_context()), kind, delay_on_mvars });
        Ok(mv)
    }

    pub(super) fn auto_param_hole(&mut self, code: Syntax, reference: &Syntax, ty: Expr, kind: TacticKind) -> R<Expr> {
        use crate::syntax::Info;
        let info = match reference.head_info() {
            Some(Info::Orig { pos, end, .. } | Info::Synth { pos, end, .. }) => Info::Synth { pos, end, canonical: false },
            _ => Info::None,
        };
        let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), code]).with_source_info_recursive(info);
        let value = self.mk_tactic_mvar(&by, ty, kind, false)?;
        self.add_term_info(&by, value, None, None, super::info_tree::Elaborator::Anonymous, false);
        Ok(value)
    }

    /// Lean's `runTactic` (reporting): run the `by` block `by` on the goal `mvar`. Goals it leaves are reported
    /// (`reportUnsolvedGoals`) and admitted; under `errToSorry` its failure is logged and the goal's metavariables
    /// admitted. A proof leaves a module's exporting context: the tactics run on a fresh goal, whose proof becomes an
    /// auxiliary theorem made back in the exporting context, so that the exported term mentions no private
    /// declaration.
    pub(super) fn run_tactic(&mut self, mvar: u32, by: &Syntax, kind: TacticKind) -> R<()> {
        let d = self.m.mdecl(mvar).clone();
        let saved_lctx = self.m.lctx();
        self.m.set_lctx(d.lctx);
        let leaving = self.module_file && self.exporting() && !self.m.opts().proofs_in_public && self.m.is_prop(d.ty);
        self.m.set_lctx(saved_lctx);
        self.m.instantiate_mvar_decl_mvars(mvar);
        let d = self.m.mdecl(mvar).clone();
        let goal = if leaving {
            let saved_lctx = self.m.lctx();
            self.m.set_lctx(d.lctx);
            let fresh = self.m.new_mvar(d.ty, d.kind);
            self.m.set_lctx(saved_lctx);
            self.mvar_id(fresh)
        } else {
            mvar
        };
        // `withExporting (isExporting := wasExporting && !isNoLongerExporting)` around the run, its report and its
        // error handler; the proof's auxiliary theorem is made back in the exporting context.
        if leaving {
            self.set_exporting(false);
        }
        let r = (|| {
            let remaining = self.tactic_run(goal, &by.arg(1), kind)?;
            if !remaining.is_empty() {
                self.log_tactic_kind_error(by, kind)?;
                self.report_unsolved_goals(&remaining)?;
            }
            if leaving {
                let fresh = self.m.st().mvar(goal);
                let e = self.m.instantiate_mvars(fresh);
                let e = if matches!(self.m.st_ref().get(e), E::FVar(_)) {
                    e
                } else {
                    let saved_lctx = self.m.lctx();
                    self.m.set_lctx(d.lctx);
                    let ty = self.m.instantiate_mvars(d.ty);
                    let cache = !self.has_sorry(e);
                    let base = self.aux_name_base;
                    self.set_exporting(true);
                    let r = self.mk_aux_theorem(ty, e, base, cache);
                    self.set_exporting(false);
                    self.m.set_lctx(saved_lctx);
                    r?
                };
                self.m.assign(mvar, e);
            }
            Ok(())
        })();
        let r = match r {
            // `tryCatchRuntimeEx`; the native stack guard's failure is not Lean's.
            Err(ex) if !crate::stack::exceeded() => (|| {
                self.log_tactic_kind_error(by, kind)?;
                if !self.err_to_sorry {
                    return Err(ex);
                }
                let g = self.m.st().mvar(goal);
                let g = self.m.instantiate_mvars(g);
                for m in self.m.get_mvars(g) {
                    self.admit_goal(m, true)?;
                }
                self.log_exception(&ex)
            })(),
            r => r,
        };
        if leaving {
            self.set_exporting(true);
        }
        r
    }

    /// Lean's `Tactic.run`: `code` on the goal `g` in a fresh tactic context (recovering, except an auto-param's block:
    /// `maybeWithoutRecovery`), then the synthetic metavariables it left synthesized; the goals it leaves (also after
    /// `throwAbortTactic`).
    fn tactic_run(&mut self, g: u32, code: &Syntax, kind: TacticKind) -> R<Goals> {
        let saved_lctx = self.m.lctx();
        let saved_pending = std::mem::take(&mut self.pending);
        // The enclosing synthesis step's permission to run tactic blocks is not the tactic's: its
        // own elaborations synthesize as their callers ask (Lean's `runTactics` argument).
        let saved_run = std::mem::replace(&mut self.run_tactics, false);
        let recover = !matches!(kind, TacticKind::AutoParam(_) | TacticKind::FieldAutoParam(..));
        let saved_recover = std::mem::replace(&mut self.tactic_recover, recover);
        let mut goals: Goals = vec![g];
        let r = self.with_err_to_sorry(recover, |me| {
            me.eval_tactic(code, &mut goals)?;
            me.synthesize(Postpone::No)
        });
        self.tactic_recover = saved_recover;
        self.run_tactics = saved_run;
        self.pending = saved_pending;
        self.m.set_lctx(saved_lctx);
        match r {
            Ok(()) | Err(Ex::AbortTactic) => {
                self.prune(&mut goals);
                Ok(goals)
            }
            Err(ex) => Err(ex),
        }
    }

    /// `TacticMVarKind.logError`: an auto-param's block that fails says whose default it is.
    fn log_tactic_kind_error(&mut self, by: &Syntax, kind: TacticKind) -> R<()> {
        let names = &self.m.st_ref().names;
        let msg = match kind {
            TacticKind::Term => return Ok(()),
            TacticKind::AutoParam(a) => format!("could not synthesize default value for parameter '{}' using tactics", names.display(a)),
            TacticKind::FieldAutoParam(f, s) => {
                format!("could not synthesize default value for field '{}' of '{}' using tactics", names.display(f), names.display(s))
            }
        };
        self.log_at(by, super::log::Severity::Error, msg.into())
    }

    /// Drop solved goals.
    pub(super) fn prune(&mut self, goals: &mut Goals) {
        goals.retain(|&g| !self.m.is_assigned(g));
    }

    pub(super) fn main_goal_pub(&mut self, goals: &mut Goals) -> R<u32> {
        self.main_goal(goals)
    }
    pub(super) fn tac_assumption_pub(&mut self, goals: &mut Goals) -> R<()> {
        self.tac_assumption(goals)
    }

    /// The main goal (Lean's `getMainGoal`, which drops solved goals in front).
    pub(super) fn main_goal(&mut self, goals: &mut Goals) -> R<u32> {
        while let Some(&g) = goals.first() {
            if !self.m.is_assigned(g) {
                return Ok(g);
            }
            goals.remove(0);
        }
        err("no goals to be proved")
    }

    /// The instantiated target of goal `g`, with the local context set to the goal's.
    pub(super) fn enter_goal(&mut self, g: u32) -> Expr {
        let d = self.m.mdecl(g);
        let (ty, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        self.m.instantiate_mvars(ty)
    }

    /// Lean's `evalTactic` on a tactic or a tactic sequence.
    /// The equation lemmas of the recursive definitions among `grind`'s parameters, realized as the native elaborator
    /// makes them before Lean's `grind` asks for them (`getEqnsFor?`), as for the `grind` attribute.
    fn realize_grind_param_eqns(&mut self, params: &Syntax) -> R<()> {
        let mut ids = Vec::new();
        let mut stack = vec![params.clone()];
        while let Some(s) = stack.pop() {
            if s.is_ident() {
                ids.push(s);
            } else {
                stack.extend(s.args().iter().cloned());
            }
        }
        for id in ids {
            let Some(n) = id.ident_name() else { continue };
            let Ok(cs) = self.resolve_name(n, id.pre(), &[]) else { continue };
            for (f, fs) in cs {
                if let (true, Some(c)) = (fs.is_empty(), self.m.st_ref().const_name(f))
                    && matches!(self.m.find(c).map(|k| &k.kind), Some(crate::env::Kind::Def { .. }))
                    && self.is_recursive_definition(c)
                {
                    self.eqns_for(c)?;
                }
            }
        }
        Ok(())
    }

    /// `evalTactic`: the tactic `stx` on `goals`, under its info node (`withTacticInfoContext`) with the unsolved
    /// goals before and after it.
    pub(super) fn eval_tactic(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.with_ref(stx, |me| me.with_inc_rec_depth(|me| me.with_tactic_info(stx, stx.kind(), goals, |me, gs| me.eval_tactic_core(stx, gs))))
    }

    fn with_tactic_info(
        &mut self, stx: &Syntax, kind: Name, goals: &mut Goals, f: impl FnOnce(&mut Self, &mut Goals) -> R<()>,
    ) -> R<()> {
        if stx.is_missing() || !self.info.enabled {
            return f(self, goals);
        }
        let before = self.unsolved_goals(goals);
        let dump_before = crate::tactic_dump::selected(stx).then(|| crate::tactic_dump::goals(self, &before));
        let elaborator = super::info_tree::Elaborator::TacticKind(kind);
        self.push_info_frame();
        let r = f(self, goals);
        let after = self.unsolved_goals(goals);
        let children = self.pop_info_frame();
        let dump = dump_before.map(|before| (before, crate::tactic_dump::goals(self, &after)));
        let info = super::info_tree::Info::Tactic { elaborator, stx: stx.clone(), goals_before: before, goals_after: after };
        if let Some((before, after)) = dump {
            let error = r.as_ref().err().map(|e| format!("{e:?}"));
            crate::tactic_dump::record(self, &info, before, after, error);
        }
        self.info.trees.push(super::info_tree::Tree::Node(info, children));
        r
    }

    /// `getUnsolvedGoals`.
    fn unsolved_goals(&self, goals: &Goals) -> Vec<u32> {
        goals.iter().copied().filter(|&g| !self.m.is_assigned(g)).collect()
    }

    fn eval_tactic_core(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        // Each tactic starts in the main goal's context (`withMainContext`).
        if let Some(&g) = goals.iter().find(|&&g| !self.m.is_assigned(g)) {
            self.enter_goal(g);
        }
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.null {
            // Lean's `evalTactic` runs the tactic sequences built by macros with `mkNullNode`.
            for t in stx.args() {
                self.eval_tactic(t, goals)?;
            }
            return Ok(());
        }
        if k == kk.tactic_seq {
            return self.eval_tactic(&stx.arg(0), goals);
        }
        if k == kk.tactic_seq1 {
            return self.eval_seq_items(&stx.arg(0), goals);
        }
        if k == kk.tactic_seq_bracketed {
            // Lean's `evalTacticSeqBracketed`: `closeUsingOrAdmit` at the closing brace.
            return self.with_ref(&stx.arg(2), |me| me.close_using_or_admit(goals, |me, gs| me.eval_seq_items(&stx.arg(1), gs)));
        }
        // `expandEval`: the module's own tactic macros are the latest of their kinds, tried before the elaborators
        // and Lean's own macros (natively ported ones among them), which run when the expansion fails.
        let mut macro_err = None;
        if let Some(x) = self.module_macro_expand(stx) {
            match self.backtracking(goals, |me, gs| me.with_macro_expansion_info(stx, &x, |me| me.eval_tactic(&x, gs))) {
                Ok(()) => return Ok(()),
                Err(e) => macro_err = Some(e),
            }
        }
        let kk = &self.k;
        if k == kk.tactic_exact {
            return self.tac_exact(&stx.arg(1), goals);
        }
        if k == kk.tactic_open {
            // Lean's `evalOpen`: the tactic in a scope with the `open`'s declarations.
            let saved = self.scope.clone();
            let r = (|| {
                self.process_open(&stx.arg(1))?;
                self.m.set_scope(&self.scope.active.clone(), &self.scope.local_instances.clone(), &self.scope.erased_instances.clone());
                self.eval_tactic(&stx.arg(3), goals)
            })();
            self.scope = saved;
            self.m.set_scope(&self.scope.active.clone(), &self.scope.local_instances.clone(), &self.scope.erased_instances.clone());
            return r;
        }
        if k == kk.tactic_congr {
            return self.tac_congr(stx, goals);
        }
        if k == kk.tactic_ext {
            return self.tac_ext(stx, goals);
        }
        if k == kk.tactic_if || k == kk.tactic_dep_if {
            return self.tac_if(stx, k == kk.tactic_dep_if, goals);
        }
        if k == kk.tactic_calc {
            // Lean's `evalCalc`, without extending the relation by a last step: the `calc` term
            // against the target, its unassigned holes new goals.
            let term = Syntax::node(self.k.calc, stx.args().to_vec());
            return self.tac_refine(&term, goals);
        }
        if k == kk.tactic_refine || k == kk.tactic_refine_prime {
            return self.refine_core(&stx.arg(1), goals, k == kk.tactic_refine_prime);
        }
        if k == kk.tactic_apply {
            return self.tac_apply(&stx.arg(1), goals);
        }
        if k == kk.tactic_intro {
            return self.tac_intro(stx, goals);
        }
        if k == kk.tactic_intro_match {
            return self.tac_intro_match(stx, goals);
        }
        if k == kk.tactic_rfl {
            return self.tac_rfl(goals);
        }
        if k == kk.tactic_constructor {
            return self.tac_constructor(goals);
        }
        if k == kk.tactic_assumption {
            return self.tac_assumption(goals);
        }
        if k == kk.tactic_cdot {
            // Lean's `evalTacticCDot`: `closeUsingOrAdmit` under `withCaseRef`.
            let r = Syntax::node(self.k.null, vec![stx.arg(0), stx.arg(1)]);
            return self.with_ref(&r, |me| me.tac_focus(&stx.arg(1), goals));
        }
        if k == kk.tactic_rw || k == kk.tactic_rewrite || k == kk.tactic_erw {
            // `erw` is `rw (transparency := .default)`.
            let erw = k == kk.tactic_erw;
            if erw {
                self.rw_transparency = T::Default;
            }
            let r = self.rw_config(&stx.arg(1)).and_then(|_| self.tac_rewrite(&stx.arg(2), &stx.arg(3), goals));
            self.rw_transparency = T::Reducible;
            self.rw_occs = Occs::All;
            r?;
            if k != self.k.tactic_rewrite {
                // `rw` is `rewrite` followed by `try (with_reducible rfl)`.
                let s = self.save_elab();
                let mut gs = goals.clone();
                let old = self.m.transparency();
                self.m.set_transparency(T::Reducible);
                let ok = self.tac_rfl(&mut gs);
                self.m.set_transparency(old);
                match ok {
                    Ok(()) => *goals = gs,
                    Err(_) => self.restore_elab(&s),
                }
            }
            return Ok(());
        }
        if k == kk.tactic_exact_mod_cast {
            return self.tac_exact_mod_cast(stx, goals);
        }
        if k == kk.tactic_norm_cast {
            return self.tac_norm_cast(stx, goals);
        }
        if k == kk.tactic_push_cast {
            return self.tac_push_cast(stx, goals);
        }
        if k == kk.tactic_simp_all {
            return self.tac_simp_all(stx, goals);
        }
        if k == kk.tactic_classical {
            return self.tac_classical(stx, goals);
        }
        if k == kk.tactic_nth_rw {
            // Mathlib's `nth_rw ns [rules]` is `rw (occs := .pos ns) [rules]`; its `ppSpace` is the
            // empty node before the numbers.
            let mut occs = Vec::new();
            for n in stx.arg(3).args() {
                let Some(v) = n.arg(0).atom_val().and_then(|a| a.parse().ok()) else { return err("nth_rw: occurrence expected") };
                occs.push(v);
            }
            self.rw_occs = Occs::Pos(occs);
            let r = self.tac_rewrite(&stx.arg(4), &stx.arg(5), goals);
            self.rw_occs = Occs::All;
            r?;
            let s = self.save_elab();
            let mut gs = goals.clone();
            let old = self.m.transparency();
            self.m.set_transparency(T::Reducible);
            let ok = self.tac_rfl(&mut gs);
            self.m.set_transparency(old);
            match ok {
                Ok(()) => *goals = gs,
                Err(_) => self.restore_elab(&s),
            }
            return Ok(());
        }
        if k == kk.tactic_exacts {
            // Batteries' `exacts [es,*]`: `exact e` for each, then `done`.
            for e in stx.arg(2).args().iter().filter(|a| a.atom_val().is_none()) {
                self.tac_exact(e, goals)?;
            }
            self.prune(goals);
            if !goals.is_empty() {
                return err("exacts: unsolved goals");
            }
            return Ok(());
        }
        if k == kk.tactic_suffices {
            // `suffices d` is `refine_lift suffices d; ?_`, and `suffices x : t rhs; b` is
            // `have x : t := b; rhs` (Lean's `expandSuffices`).
            let d = stx.arg(1);
            // Without a name, `this` with the hygiene of the declaration (`HygieneInfo.mkIdent`).
            let name = match d.arg(0).arg(0).ident_name() {
                Some(n) if d.arg(0).kind() == self.k.hygiene_info => {
                    let (_, scopes) = self.split_macro_scopes(n);
                    let this = self.m.n("this");
                    Some(self.review(this, scopes))
                }
                n => n,
            };
            let id = Syntax::node(self.k.null, vec![name.map(Syntax::ident).unwrap_or_else(|| Syntax::node(self.k.null, vec![]))]);
            let ty = Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![Syntax::atom(":"), d.arg(1)])]);
            let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
            let decl = Syntax::node(self.k.null, vec![Syntax::node(self.k.let_id_decl, vec![id, Syntax::node(self.k.null, vec![]), ty, Syntax::atom(":="), hole])]);
            let rhs = d.arg(2);
            let body = if rhs.atom_val().is_none() && rhs.arg(0).atom_val() == Some("by") {
                Syntax::node(self.k.by_tactic, rhs.args().to_vec())
            } else {
                rhs.arg(1)
            };
            let t = Syntax::node(self.k.have_, vec![Syntax::atom("have"), Syntax::node(self.k.null, vec![]), decl, Syntax::node(self.k.null, vec![]), body]);
            let t = Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%"), t]);
            return self.tac_refine(&t, goals);
        }
        if k == kk.tactic_injection {
            return self.tac_injection(stx, goals);
        }
        if k == kk.tactic_dep_rw {
            return self.tac_dep_rw(stx, goals);
        }
        if k == kk.tactic_replace {
            // Lean's `evalReplace`: `have d`, then the hypotheses of the old context named like
            // the variables `d` binds are cleared where possible.
            let g = self.main_goal(goals)?;
            self.enter_goal(g);
            let mut olds = Vec::new();
            for n in self.have_decl_vars(&stx.arg(1)) {
                if let Some((x, fs)) = self.resolve_local(n)
                    && fs.is_empty()
                {
                    olds.push(self.m.fvar_id(x));
                }
            }
            let config = Syntax::node(self.k.let_config, vec![Syntax::node(self.k.null, vec![])]);
            let have = Syntax::node(self.k.tactic_have, vec![Syntax::atom("have"), config, stx.arg(1)]);
            self.eval_tactic(&have, goals)?;
            for x in olds {
                let g = self.main_goal(goals)?;
                if let Ok(g2) = self.clear(g, x) {
                    goals[0] = g2;
                }
            }
            return Ok(());
        }
        if k == kk.tactic_exists {
            // `exists xs,*` is `refine ⟨xs,*, ?_⟩; try trivial`.
            let mut items = stx.arg(1).args().to_vec();
            items.push(Syntax::atom(","));
            items.push(Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]));
            let t = Syntax::node(self.k.anonymous_ctor, vec![Syntax::atom("⟨"), Syntax::node(self.k.null, items), Syntax::atom("⟩")]);
            self.tac_refine(&t, goals)?;
            let _ = self.backtracking(goals, |me, gs| me.tac_trivial(gs));
            return Ok(());
        }
        if k == kk.tactic_generalize {
            return self.tac_generalize(stx, goals);
        }
        if k == kk.tactic_contradiction {
            return self.tac_contradiction(goals);
        }
        if k == kk.tactic_trivial {
            return self.tac_trivial(goals);
        }
        if k == kk.tactic_conv {
            return self.tac_conv(stx, goals);
        }
        if k == kk.tactic_rwa || k == kk.tactic_rwa_at {
            return self.tac_rwa(stx, k == kk.tactic_rwa_at, goals);
        }
        if k == kk.tactic_simp {
            return self.tac_simp(stx, goals);
        }
        if k == kk.tactic_simpa || k == kk.tactic_simpa_using_bang {
            return self.tac_simpa(stx, goals);
        }
        if k == kk.tactic_omega {
            // Lean's `evalOmega`: `assumption` first, at reducible and instance transparency, to avoid constructing
            // an unneeded proof.
            let s = self.save_elab();
            let mut gs = goals.clone();
            let old = self.m.transparency();
            self.m.set_transparency(T::Instances);
            let r = self.tac_assumption(&mut gs);
            self.m.set_transparency(old);
            if r.is_ok() {
                *goals = gs;
                return Ok(());
            }
            self.restore_elab(&s);
            return self.tac_omega(goals);
        }
        if k == kk.tactic_rcases {
            return self.tac_rcases(stx, goals);
        }
        if k == kk.tactic_obtain {
            return self.tac_obtain(stx, goals);
        }
        if k == kk.tactic_rintro {
            return self.tac_rintro(stx, goals);
        }
        if k == kk.tactic_intros {
            return self.tac_intros(stx, goals);
        }
        if k == kk.tactic_expose_names {
            let g = self.main_goal_pub(goals)?;
            goals[0] = self.expose_names(g)?;
            return Ok(());
        }
        if k == kk.tactic_rename_i {
            return self.tac_rename_i(stx, goals);
        }
        if k == kk.tactic_rename {
            return self.tac_rename(stx, goals);
        }
        if k == kk.tactic_case || k == kk.tactic_case_prime {
            return self.tac_case(stx, goals, k == kk.tactic_case);
        }
        if k == kk.tactic_fail {
            return self.tac_fail(stx, goals);
        }
        if k == kk.tactic_with_reducible {
            let old = self.m.transparency();
            self.m.set_transparency(crate::meta::Transparency::Reducible);
            let r = self.eval_tactic(&stx.arg(1), goals);
            self.m.set_transparency(old);
            return r;
        }
        if k == kk.tactic_seq1_sep {
            return self.eval_seq_items(&stx.arg(0), goals);
        }
        if k == kk.tactic_subst_vars {
            let g = self.main_goal_pub(goals)?;
            goals[0] = self.subst_vars(g)?;
            return Ok(());
        }
        if k == kk.tactic_delta {
            return self.tac_delta(stx, goals);
        }
        if k == kk.tactic_cbv {
            return self.tac_cbv(stx, goals);
        }
        if k == kk.tactic_decide_cbv {
            return self.tac_decide_cbv(goals);
        }
        if k == kk.tactic_rotate_left || k == kk.tactic_rotate_right {
            return self.tac_rotate(stx, goals, k == kk.tactic_rotate_left);
        }
        if k == kk.tactic_guard_target {
            return self.tac_guard_target(stx, goals);
        }
        if k == kk.tactic_guard_hyp {
            return self.tac_guard_hyp(stx, goals);
        }
        if k == kk.tactic_repeat_prime {
            return self.tac_repeat_prime(stx, goals);
        }
        if k == kk.tactic_match {
            return self.tac_match(stx, goals);
        }
        if k == kk.tactic_subst_eqs {
            let g = self.main_goal_pub(goals)?;
            match self.subst_eqs(g)? {
                Some(g) => goals[0] = g,
                None => {
                    goals.remove(0);
                }
            }
            return Ok(());
        }
        if k == kk.tactic_revert {
            return self.tac_revert(stx, goals);
        }
        if k == kk.tactic_clear {
            return self.tac_clear(stx, goals);
        }
        if k == kk.tactic_exfalso {
            return self.tac_exfalso(goals);
        }
        if k == kk.tactic_change {
            return self.tac_change(&stx.arg(1), &stx.arg(2), goals);
        }
        if k == kk.tactic_show || k == kk.tactic_show_mathlib {
            return self.tac_change(&stx.arg(1), &Syntax::node(self.k.null, vec![]), goals);
        }
        if k == kk.tactic_decide {
            return self.tac_decide(stx, goals);
        }
        if k == kk.tactic_get_elem {
            return self.tac_get_elem(goals);
        }
        if k == kk.tactic_split {
            return self.tac_split(stx, goals);
        }
        if k == kk.tactic_funext {
            return self.tac_funext(&stx.arg(1), goals);
        }
        if k == kk.tactic_by_cases {
            return self.tac_by_cases(stx, goals);
        }
        if k == kk.tactic_left || k == kk.tactic_right {
            return self.tac_left_right(k == kk.tactic_right, goals);
        }
        if k == kk.tactic_induction {
            return self.tac_induction(stx, goals);
        }
        if k == kk.tactic_cases {
            return self.tac_cases(stx, goals);
        }
        if k == kk.tactic_subst {
            for h in stx.arg(1).args() {
                let g = self.main_goal(goals)?;
                self.enter_goal(g);
                let e = self.elab_term_for_apply(h, Postpone::No)?;
                let E::FVar(x) = self.m.st_ref().get(e) else { return err("subst: expected a reference to a local variable") };
                let d = self.m.fdecl(x);
                goals[0] = if d.val.is_some() && !d.nondep { self.subst_let(g, x)? } else { self.subst(g, x)? };
            }
            return Ok(());
        }
        if k == kk.tactic_unfold {
            return self.tac_unfold(stx, goals);
        }
        if k == kk.tactic_dsimp {
            return self.tac_dsimp(stx, goals);
        }
        if k == kk.tactic_then_all {
            // `t <;> u`: `focus (t; all_goals u)`.
            let g = self.main_goal(goals)?;
            let mut inner = vec![g];
            self.eval_tactic(&stx.arg(0), &mut inner)?;
            self.all_goals(&stx.arg(2), &mut inner)?;
            goals.splice(0..1, inner);
            return Ok(());
        }
        if k == kk.tactic_first {
            let alts = stx.arg(1);
            let Some((last, earlier)) = alts.args().split_last() else { return err("first: no alternatives") };
            for alt in earlier {
                let result = self.without_recover(|me| {
                    me.discarding(|me| me.backtracking(goals, |me, gs| me.eval_tactic(&alt.arg(1), gs)))
                });
                if result.is_ok() { return Ok(()); }
            }
            return self.eval_tactic(&last.arg(1), goals);
        }
        if k == kk.tactic_try {
            // `first | tac | skip`.
            let _ = self.discarding(|me| me.without_recover(|me| me.backtracking(goals, |me, gs| me.eval_tactic(&stx.arg(1), gs))));
            return Ok(());
        }
        if k == kk.tactic_all_goals {
            return self.all_goals(&stx.arg(1), goals);
        }
        if k == kk.tactic_any_goals {
            let mut out = Vec::new();
            let mut any = false;
            for g in goals.clone() {
                if self.m.is_assigned(g) {
                    continue;
                }
                let mut gs = vec![g];
                if self.discarding(|me| me.backtracking(&mut gs, |me, gs| me.eval_tactic(&stx.arg(1), gs))).is_ok() {
                    any = true;
                }
                out.extend(gs);
            }
            if !any {
                return err("any_goals: the tactic failed on all goals");
            }
            *goals = out;
            return Ok(());
        }
        if k == kk.tactic_ac_rfl {
            return self.tac_ac_rfl(goals);
        }
        if k == kk.tactic_fin_cases {
            return self.tac_fin_cases(stx, goals);
        }
        if k == kk.tactic_beta_reduce {
            return self.tac_beta_reduce(stx, goals);
        }
        if k == kk.tactic_apply_at {
            return self.tac_apply_at(stx, goals);
        }
        if k == kk.tactic_swap {
            // Batteries' `swap` is `pick_goal 2`.
            if goals.len() < 2 {
                return err("swap: not enough goals");
            }
            let g = goals.remove(1);
            goals.insert(0, g);
            return Ok(());
        }
        if k == kk.tactic_split_ands {
            // Batteries' `split_ands` is `repeat' refine And.intro ?_ ?_`.
            let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
            let intro = self.m.n("And.intro");
            let t = Syntax::node(self.k.app, vec![Syntax::ident(intro), Syntax::node(self.k.null, vec![hole.clone(), hole])]);
            let mut out = Vec::new();
            for g in std::mem::take(goals) {
                self.repeat_prime(&t, g, &mut out)?;
            }
            *goals = out;
            return Ok(());
        }
        if k == kk.tactic_repeat {
            // Lean's `evalRepeat`: `t` until it fails, without recovery.
            return self.without_recover(|me| {
                for _ in 0..100_000 {
                    if me.backtracking(goals, |me, gs| me.eval_tactic(&stx.arg(1), gs)).is_err() {
                        break;
                    }
                    if me.main_goal(goals).is_err() {
                        break;
                    }
                }
                Ok(())
            });
        }
        if k == kk.tactic_skip {
            return Ok(());
        }
        if k == kk.tactic_paren {
            return self.eval_tactic(&stx.arg(1), goals);
        }
        if k == kk.tactic_next || k == kk.tactic_focus {
            let seq = if k == kk.tactic_next { stx.arg(3) } else { stx.arg(1) };
            if k == kk.tactic_focus {
                let g = self.main_goal(goals)?;
                let mut inner = vec![g];
                self.eval_tactic(&seq, &mut inner)?;
                goals.splice(0..1, inner);
                return Ok(());
            }
            // `next xs => tac` is `case _ xs => tac`: the last inaccessible hypotheses named `xs`.
            if stx.arg(1).nargs() > 0 {
                self.tac_rename_i(stx, goals)?;
            }
            let r = Syntax::node(self.k.null, vec![stx.arg(2), seq.clone()]);
            return self.with_ref(&r, |me| me.tac_focus(&seq, goals));
        }
        if k == kk.tactic_done {
            return self.tactic_done(goals);
        }
        if k == kk.tactic_let {
            // `let d` is `refine_lift let d; ?_`.
            let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
            let t = Syntax::node(self.k.let_, vec![Syntax::atom("let"), stx.arg(1), stx.arg(2), Syntax::node(self.k.null, vec![]), body]);
            return self.refine_lift(t, goals);
        }
        if k == kk.tactic_let_i || k == kk.tactic_have_i {
            // `letI d`/`haveI d` (as Mathlib's linter declares them): `refine_lift letI d; ?_`.
            let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
            let (kind, kw) = if k == kk.tactic_let_i { (self.k.let_i, "letI") } else { (self.k.have_i, "haveI") };
            let t = Syntax::node(kind, vec![Syntax::atom(kw), stx.arg(1), stx.arg(2), Syntax::node(self.k.null, vec![]), body]);
            return self.refine_lift(t, goals);
        }
        if k == kk.tactic_have {
            let decl = stx.arg(2).arg(0);
            if decl.kind() == self.k.let_id_decl && decl.arg(2).nargs() > 0 && decl.arg(4).kind() == self.k.by_tactic {
                // `have id bs* : type := by tacs` is `focus (refine no_implicit_lambda% (have id bs* : type := ?body; ?_);
                // case body => tacs)`: the tactics run on the goal `?body` itself, not as a term-level `by` (which
                // would leave the exporting context for a proof).
                // The macro's `body` is hygienic: each expansion's hole is its own.
                let body_id = self.m.n("body");
                let k = self.m.num_mvars() as u64;
                let body_id = self.m.st().names.num(body_id, k);
                let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(body_id)]);
                let mut dargs = decl.args().to_vec();
                dargs[4] = body;
                let decl2 = Syntax::node(self.k.let_id_decl, dargs);
                let mut largs = stx.arg(2).args().to_vec();
                largs[0] = decl2;
                let let_decl = Syntax::node(stx.arg(2).kind(), largs);
                let rest = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
                let t = Syntax::node(self.k.have_, vec![Syntax::atom("have"), stx.arg(1), let_decl, Syntax::node(self.k.null, vec![]), rest]);
                let t = Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%"), t]);
                let mut main = vec![self.main_goal(goals)?];
                self.tac_refine(&t, &mut main)?;
                // `case body => tacs`: the goal tagged `body`.
                let i = self.find_tag(&main, body_id).ok_or_else(|| crate::meta::Ex::Error("Case tag `body` not found.".into()))?;
                let mut gs = vec![main.remove(i)];
                self.eval_tactic(&decl.arg(4).arg(1), &mut gs)?;
                self.prune(&mut gs);
                if let Some(&g) = gs.first() {
                    let ty = self.m.mdecl(g).ty;
                    let ty = self.m.instantiate_mvars(ty);
                    return err(format!("unsolved goals: {}", self.show(ty)));
                }
                // `refine_lift`'s `rotate_right`: the main goal first.
                if !main.is_empty() { main.rotate_right(1); }
                goals.splice(0..1, main);
                return Ok(());
            }
            // `have d` is `refine_lift have d; ?_`.
            let body = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), self.hole_stx()]);
            let t = Syntax::node(self.k.have_, vec![Syntax::atom("have"), stx.arg(1), stx.arg(2), Syntax::node(self.k.null, vec![]), body]);
            return self.refine_lift(t, goals);
        }
        if k == self.k.tactic_grind || k == self.k.tactic_grind_trace {
            self.realize_grind_param_eqns(&stx.arg(3))?;
        }
        if let Some(r) = self.lean_meta_tactic(stx, goals) {
            return r;
        }
        if let Some(e) = macro_err {
            return Err(e);
        }
        err(format!("tactic not supported: {}", self.m.st_ref().names.display(k)))
    }

    /// Lean's `repeat'` of the `refine` term `t` from goal `g`: on each new goal again, a goal kept
    /// where it fails.
    fn repeat_prime(&mut self, t: &Syntax, g: u32, out: &mut Goals) -> R<()> {
        let mut gs = vec![g];
        if self.backtracking(&mut gs, |me, gs| me.tac_refine(t, gs)).is_err() {
            out.push(g);
            return Ok(());
        }
        for g2 in gs {
            self.repeat_prime(t, g2, out)?;
        }
        Ok(())
    }

    /// Run `f` on the goals; on failure restore the state and the goals (Lean's tactic
    /// `saveState`/`restore` around a `try`).
    /// Run `f`, whose failure's message the caller drops (`discarding_errors`).
    pub(super) fn discarding<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.discarding_errors += 1;
        let r = f(self);
        self.discarding_errors -= 1;
        r
    }

    /// Lean's `withoutRecover` sets the reader context for the entire tactic, including interpreted calls.

    pub(super) fn backtracking(&mut self, goals: &mut Goals, f: impl FnOnce(&mut Self, &mut Goals) -> R<()>) -> R<()> {
        let s = self.save_elab();
        let saved_goals = goals.clone();
        let lctx = self.m.lctx();
        let r = f(self, goals);
        if let Err(e) = &r {
            // A gap in native coverage would otherwise surface only as a later, different failure.
            if self.trace
                && let crate::meta::Ex::Error(msg) = e
                && msg.contains("not supported")
            {
                eprintln!("{:w$}backtracked over: {msg}", "", w = self.depth * 2);
            }
            self.restore_elab(&s);
            *goals = saved_goals;
            self.m.set_lctx(lctx);
        }
        r
    }

    /// Lean's `evalAllGoals`: `t` on each goal, the new goals in order. Under `recover`, a goal `t` fails on is
    /// admitted (the state restored, the messages kept) and the tactic aborts after the last goal.
    fn all_goals(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let mut out = Vec::new();
        let mut abort = false;
        for g in goals.clone() {
            if self.m.is_assigned(g) {
                continue;
            }
            let mut gs = vec![g];
            let saved = self.save_elab();
            let lctx = self.m.lctx();
            match self.eval_tactic(t, &mut gs) {
                Ok(()) => out.extend(gs),
                Err(ex) if self.tactic_recover && !ex.is_runtime() => {
                    self.log_exception(&ex)?;
                    let messages = self.messages.clone();
                    self.restore_elab(&saved);
                    self.messages = messages;
                    self.m.set_lctx(lctx);
                    self.admit_goal(g, true)?;
                    abort = true;
                }
                Err(ex) => return Err(ex),
            }
        }
        if abort {
            return Err(Ex::AbortTactic);
        }
        *goals = out;
        Ok(())
    }

    fn hole_stx(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }

    fn eval_seq_items(&mut self, items: &Syntax, goals: &mut Goals) -> R<()> {
        for t in items.args() {
            if t.atom_val().is_some() || t.kind() == self.k.null {
                continue;
            }
            self.eval_tactic(t, goals)?;
        }
        Ok(())
    }

    /// Lean's `Tactic.runTermElab` shares the tactic's pending synthetic metavariables.
    /// A tactic alternative elaborates terms with error recovery disabled.
    fn run_term_elab<T>(&mut self, postpone: Postpone, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.err_to_sorry;
        self.err_to_sorry &= self.tactic_recover;
        let result = f(self).and_then(|value| {
            self.synthesize(postpone)?;
            Ok(value)
        });
        self.err_to_sorry = saved;
        result
    }

    /// `Tactic.elabTerm`: the expected type guides elaboration, and synthesis runs at the term's source ref.
    pub(super) fn elab_tactic_term(&mut self, stx: &Syntax, target: Option<Expr>, postpone: Postpone) -> R<Expr> {
        self.with_ref(stx, |me| {
            let value = me.run_term_elab(postpone, |me| me.elab_term(stx, target, true, true))?;
            Ok(me.m.instantiate_mvars(value))
        })
    }

    /// Lean's `Tactic.elabTermEnsuringType` (without postponing): the term, and its type unified
    /// with the target, synthetic opaque metavariables assignable.
    fn tac_elab_ensuring(&mut self, stx: &Syntax, target: Option<Expr>) -> R<Expr> {
        let e = self.elab_tactic_term(stx, target, Postpone::No)?;
        if let Some(t) = target {
            let et = self.m.infer(e)?;
            let old = self.m.cfg_mut().assign_synthetic_opaque;
            self.m.cfg_mut().assign_synthetic_opaque = true;
            let ok = self.m.is_def_eq(et, t);
            self.m.cfg_mut().assign_synthetic_opaque = old;
            if !ok? {
                return self.throw_type_mismatch("", t, et, e);
            }
        }
        Ok(e)
    }

    /// The unassigned metavariables of `e` that are not delayed-assigned (`getMVarsNoDelayed`).
    pub(super) fn mvars_no_delayed_pub(&mut self, e: Expr) -> Vec<u32> {
        self.mvars_no_delayed(e)
    }
    /// Lean's `getMVarsNoDelayed`.
    fn mvars_no_delayed(&mut self, e: Expr) -> Vec<u32> {
        self.m.get_mvars(e).into_iter().filter(|&m| self.m.delayed(m).is_none()).collect()
    }

    fn tac_exact(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let mark = self.m.num_mvars() as u32;
        let r = self.tac_elab_ensuring(stx, Some(target))?;
        let pending = self.fresh_term_mvars(r, mark);
        self.log_unassigned_and_abort(&pending)?;
        if !self.m.checked_assign(g, r)? {
            let m = crate::md!["attempting to close the goal using", MsgData::indent_expr(r), "\nthis is often due to an occurs-check failure"];
            return self.throw_tactic_ex("exact", g, m);
        }
        goals.remove(0);
        Ok(())
    }

    /// `refine_lift e`: `focus (refine no_implicit_lambda% e; rotate_right)`, the last new goal (the body's `?_`)
    /// first.
    fn refine_lift(&mut self, e: Syntax, goals: &mut Goals) -> R<()> {
        let t = Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%"), e]);
        let mut main = vec![self.main_goal(goals)?];
        self.tac_refine(&t, &mut main)?;
        if !main.is_empty() { main.rotate_right(1); }
        goals.splice(0..1, main);
        Ok(())
    }

    /// `filterOldMVars (← getMVars e) mvarCounterSaved`.
    fn fresh_term_mvars(&mut self, e: Expr, mark: u32) -> Vec<u32> {
        self.m.get_mvars(e).into_iter().filter(|&m| m >= mark).collect()
    }

    pub(super) fn tac_refine(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.refine_core(stx, goals, false)
    }

    fn refine_core(&mut self, stx: &Syntax, goals: &mut Goals, allow_natural: bool) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let mark = self.m.num_mvars() as u32;
        let elab = if allow_natural {
            let holes = std::mem::replace(&mut self.holes_as_synthetic_opaque, true);
            let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
            let result = self.tac_elab_ensuring(stx, Some(target));
            self.m.cfg_mut().assign_synthetic_opaque = assign;
            self.holes_as_synthetic_opaque = holes;
            result
        } else {
            self.tac_elab_ensuring(stx, Some(target))
        };
        let val = elab?;
        let mut new = self.mvars_no_delayed(val);
        new.retain(|&m| m >= mark && !self.is_let_rec_aux_mvar(m));
        new.sort_unstable();
        if !allow_natural {
            let natural: Vec<_> = new.iter().copied().filter(|&m| self.m.mdecl(m).kind == MKind::Natural).collect();
            self.log_unassigned_and_abort(&natural)?;
        }
        let parent = self.m.mdecl(g).user_name;
        let suffix = self.m.n(if allow_natural { "refine'" } else { "refine" });
        self.tag_untagged_goals(parent, suffix, &new);
        let val = self.m.instantiate_mvars(val);
        if val == self.m.st().mvar(g) {
            goals.splice(1..1, new);
        } else {
            if self.mentions_mvar_raw(val, g) {
                let goal = self.m.st().mvar(g);
                return self.throw_msg(crate::md!["`refine` tactic failed, value", MsgData::indent_expr(val), "\ndepends on the main goal metavariable `", goal, "`"]);
            }
            self.m.assign(g, val);
            goals.splice(0..1, new);
        }
        Ok(())
    }

    /// Lean's `tagUntaggedGoals` numbers only the anonymous children of a multi-goal refinement.
    fn tag_untagged_goals(&mut self, parent: Name, suffix: Name, goals: &[u32]) {
        let anonymous = goals.iter().filter(|&&g| self.m.mdecl(g).user_name.is_anon()).count();
        let mut idx = 1;
        for &g in goals {
            if self.m.mdecl(g).user_name.is_anon() {
                let tag = if anonymous == 1 { parent } else {
                    let stem = self.append_index_after(suffix, idx);
                    self.m.st().names.append(parent, stem)
                };
                self.m.set_mvar_user_name(g, tag);
                idx += 1;
            }
        }
    }

    /// Lean's `isLetRecAuxMVar`: `m`'s delayed-assignment root (`getDelayedMVarRoot`) is a pending let-rec's variable.
    fn is_let_rec_aux_mvar(&self, m: u32) -> bool {
        let mut m = m;
        while let Some(d) = self.m.delayed(m) {
            m = d.pending;
        }
        self.let_recs_to_lift.iter().flatten().any(|l| l.mvar == m)
    }

    /// Lean's `declValToWhereFinally` + `mkWhereFinallyView`: the tactic sequence of a `where ... finally` clause.
    fn decl_val_where_finally(&self, val: &Syntax) -> R<Option<Syntax>> {
        let wd_opt = if val.kind() == self.k.decl_val_simple {
            val.arg(3)
        } else if val.kind() == self.k.decl_val_eqns {
            val.arg(0).arg(2)
        } else if val.kind() == self.k.where_struct_inst {
            val.arg(2)
        } else {
            return Ok(None);
        };
        if wd_opt.nargs() == 0 {
            return Ok(None);
        }
        let wd = wd_opt.arg(0);
        if wd.nargs() <= 2 || wd.arg(2).nargs() == 0 {
            return Ok(None);
        }
        let wf = wd.arg(2).arg(0);
        if wf.nargs() > 2 && wf.arg(2).nargs() > 0 {
            return err("`where ... finally` does not currently support any named sub-sections `| sectionName => ...`");
        }
        Ok(Some(wf.arg(1)))
    }

    /// Lean's `fillHolesFromWhereFinally`: solve synthetic opaque holes in this definition and its local declarations using `where ... finally`.
    pub(super) fn fill_holes_from_where_finally(&mut self, name: Name, value: Expr, val: &Syntax) -> R<Expr> {
        let value = self.m.instantiate_mvars(value);
        let Some(tactic) = self.decl_val_where_finally(val)? else {
            return Ok(value);
        };
        let locals: Vec<_> = self.let_recs_to_lift.iter().rev().flatten()
            .filter(|l| l.parent_name == name).map(|l| l.val).collect();
        let mut goals = Vec::new();
        for e in locals.into_iter().chain([value]) {
            let e = self.m.instantiate_mvars(e);
            let mut hs: Vec<u32> = self.mvars_no_delayed(e).into_iter()
                .filter(|&m| self.m.mdecl(m).kind == MKind::SyntheticOpaque && !self.is_let_rec_aux_mvar(m))
                .collect();
            hs.sort_unstable();
            hs.dedup();
            for h in hs {
                if !goals.contains(&h) {
                    goals.push(h);
                }
            }
        }
        if goals.is_empty() {
            return Ok(value);
        }
        let was_exporting = self.module_file && self.exporting();
        let private_proofs = was_exporting && goals.iter().all(|&g| {
            let d = self.m.mdecl(g).clone();
            let saved = self.m.lctx();
            self.m.set_lctx(d.lctx);
            let ty = self.m.instantiate_mvars(d.ty);
            let p = self.m.is_prop(ty);
            self.m.set_lctx(saved);
            p
        });
        let goals_run: Vec<u32> = if private_proofs {
            let saved = self.m.lctx();
            let gs = goals.iter().map(|&g| {
                let d = self.m.mdecl(g).clone();
                self.m.set_lctx(d.lctx);
                let fresh = self.m.new_mvar_named(d.ty, d.kind, d.user_name);
                self.mvar_id(fresh)
            }).collect();
            self.m.set_lctx(saved);
            gs
        } else {
            goals.clone()
        };
        if private_proofs {
            self.set_exporting(false);
        }
        let outer_decl = std::mem::replace(&mut self.decl_name, name);
        let r = self.with_aux_name_base(name, |me| me.run_tactics_on(goals_run.clone(), &[&tactic]));
        self.decl_name = outer_decl;
        if private_proofs {
            self.set_exporting(true);
        }
        r?;
        if private_proofs {
            for (&g, &g_run) in goals.iter().zip(&goals_run) {
                let d = self.m.mdecl(g_run).clone();
                let mve = self.m.st().mvar(g_run);
                let e = self.m.instantiate_mvars(mve);
                let e = if matches!(self.m.st_ref().get(e), E::FVar(_)) {
                    e
                } else {
                    let saved = self.m.lctx();
                    self.m.set_lctx(d.lctx);
                    let ty = self.m.instantiate_mvars(d.ty);
                    let cache = !self.has_sorry(e);
                    let r = self.with_aux_name_base(name, |me| me.mk_aux_theorem(ty, e, name, cache));
                    self.m.set_lctx(saved);
                    r?
                };
                self.m.assign(g, e);
            }
        }
        Ok(self.m.instantiate_mvars(value))
    }

    /// The number of arguments `ty` expects (binders after `whnf`), and whether its result has a
    /// metavariable head (`getExpectedNumArgsAux`).
    pub(super) fn expected_num_args(&mut self, ty: Expr) -> (usize, bool) {
        if let Some(n) = self.binders_over_inductive(ty) {
            return (n, false);
        }
        let saved = self.m.lctx();
        let old = self.m.transparency();
        self.m.set_transparency(T::Default);
        let (xs, body) = self.m.forall_telescope_reducing(ty);
        self.m.set_transparency(old);
        self.m.set_lctx(saved);
        let h = self.m.st_ref().app_fn(body);
        let mvar_head = matches!(self.m.st_ref().get(h), E::MVar(_));
        (xs.len(), mvar_head)
    }

    /// The number of binders of `ty` when they end in an application of an inductive type: the telescope
    /// ends there, as such a term is its own weak head normal form.
    pub(super) fn binders_over_inductive(&mut self, ty: Expr) -> Option<usize> {
        let mut body = ty;
        let mut n = 0;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(body) {
            body = b;
            n += 1;
        }
        let h = self.m.st_ref().app_fn(body);
        let c = self.m.st_ref().const_name(h)?;
        matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { .. })).then_some(n)
    }

    /// `meta_telescope` of `ty` with its universe parameters `ps` replaced by `us` (`n` at most its binders),
    /// substituting both in one pass per domain.
    pub(super) fn meta_telescope_lparams(&mut self, ty: Expr, n: usize, ps: &[Name], us: &[crate::level::Level]) -> (Vec<Expr>, Vec<BI>, Expr) {
        let mut t = ty;
        let mut ms = Vec::new();
        let mut bis = Vec::new();
        let mut lists = Vec::new();
        while ms.len() < n {
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { break };
            let d = self.m.st().instantiate_rev_lparams_with(d, &ms, ps, us, &mut lists);
            let mv = self.m.new_mvar(d, MKind::Natural);
            ms.push(mv);
            bis.push(bi);
            t = b;
        }
        let t = self.m.st().instantiate_rev_lparams_with(t, &ms, ps, us, &mut lists);
        (ms, bis, t)
    }

    /// `forallMetaTelescopeReducing ty n`: natural metavariables for the first `n` binders.
    pub(super) fn meta_telescope(&mut self, ty: Expr, n: usize) -> (Vec<Expr>, Vec<BI>, Expr) {
        let mut t = ty;
        let mut ms = Vec::new();
        let mut bis = Vec::new();
        // The binders of `t` refer to `ms[start..]`, substituted into each domain and, when reducing, the body.
        let mut start = 0;
        while ms.len() < n {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                t = self.m.st().instantiate_rev(t, &ms[start..]);
                start = ms.len();
                let reduced = self.m.whnf(t);
                if !matches!(self.m.st_ref().get(reduced), E::Pi(..)) { break; }
                t = reduced;
            }
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            let d = self.m.st().instantiate_rev(d, &ms[start..]);
            let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
            let mv = self.m.new_mvar_named(d, kind, x);
            ms.push(mv);
            bis.push(bi);
            t = b;
        }
        let t = self.m.st().instantiate_rev(t, &ms[start..]);
        (ms, bis, t)
    }

    /// Lean's `MVarId.apply`: the goal is `e` applied to new metavariables, as many as make its
    /// type unify with the target; the unassigned ones are the new goals, non-dependent first.
    pub(super) fn apply_core(&mut self, g: u32, e: Expr) -> R<Goals> {
        self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Term)
    }

    /// `approxDefEq`: `isDefEq` with the first-order, context and quasi-pattern approximations.
    pub(in crate::elab) fn approx_def_eq(&mut self, a: Expr, b: Expr) -> R<bool> {
        let old = *self.m.cfg_mut();
        let cfg = self.m.cfg_mut();
        (cfg.fo_approx, cfg.ctx_approx, cfg.quasi_pattern_approx) = (true, true, true);
        let r = self.m.is_def_eq(a, b);
        *self.m.cfg_mut() = old;
        r
    }

    /// `MVarId.applyN`: `e` applied to exactly `n` new metavariables, its type then unified with the goal `g`'s target
    /// under the requested approximation policy. Return every argument metavariable, including assigned ones.
    pub(in crate::elab) fn apply_n(&mut self, g: u32, e: Expr, n: usize, approx: bool) -> R<Goals> {
        self.with_apply_goal(g, |me, target| {
            let ety = me.m.infer(e)?;
            let (ms, _, t) = me.meta_telescope(ety, n);
            if ms.len() != n {
                let text = format!("Applied type takes fewer than {n} arguments:\n  {}", me.show(t));
                return Err(me.apply_error(crate::meta::LeanThrow::ApplyArity(n), vec![t], text));
            }
            if !me.is_def_eq_apply(t, target, approx) {
                let text = format!("Type mismatch: target is\n  {}\nbut applied expression has type\n  {}\nafter applying {n} arguments.",
                    me.show(target), me.show(t));
                return Err(me.apply_error(crate::meta::LeanThrow::ApplyNMismatch(n), vec![target, t], text));
            }
            let v = me.m.st().beta(e, &ms);
            me.m.assign(g, v);
            Ok(ms.iter().map(|&m| me.mvar_id(m)).collect())
        })
    }

    fn is_def_eq_apply(&mut self, a: Expr, b: Expr, approx: bool) -> bool {
        if approx { self.approx_def_eq(a, b) } else { self.m.is_def_eq(a, b) }.unwrap_or(false)
    }

    fn with_apply_goal(&mut self, g: u32, f: impl FnOnce(&mut Self, Expr) -> R<Goals>) -> R<Goals> {
        let outer = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (ctx, target) = (decl.lctx, decl.ty);
        self.m.set_lctx(ctx);
        let result = if self.m.is_assigned(g) {
            let goal = self.m.st().mvar(g);
            Err(self.apply_error(crate::meta::LeanThrow::ApplyAssigned, vec![goal], "the goal has already been assigned".into()))
        } else {
            f(self, target)
        };
        self.m.set_lctx(outer);
        result
    }

    pub(super) fn apply_core_cfg(&mut self, g: u32, e: Expr, cfg: ApplyConfig, subject: crate::meta::ApplySubject) -> R<Goals> {
        self.with_apply_goal(g, |me, target| me.apply_in_context(g, e, target, cfg, subject))
    }

    fn apply_in_context(&mut self, g: u32, e: Expr, target: Expr, cfg: ApplyConfig, subject: crate::meta::ApplySubject) -> R<Goals> {
        let ety = self.m.infer(e)?;
        let (num, mvar_head) = self.expected_num_args(ety);
        let start = if mvar_head {
            num
        } else {
            let (tnum, _) = self.expected_num_args(target);
            num.saturating_sub(tnum)
        };
        let mut found = None;
        for i in start..=num {
            let s = self.m.save();
            let (ms, bis, t) = self.meta_telescope(ety, i);
            if self.is_def_eq_apply(t, target, cfg.approx) {
                found = Some((ms, bis));
                break;
            }
            self.m.restore(s);
        }
        let Some((ms, bis)) = found else {
            let conclusion = if start == 0 { ety } else { self.meta_telescope(ety, start).2 };
            let goal = self.m.st().mvar(g);
            let diagnostic = crate::meta::LeanThrow::ApplyUnification { subject, conclusion: start != 0 };
            let text = format!("apply: could not unify {} with {}", self.show(conclusion), self.show(target));
            return Err(self.apply_error(diagnostic, vec![goal, e, ety, conclusion, target], text));
        };
        self.synth_app_instances(&ms, &bis, cfg.synth_assigned_instances, cfg.allow_synth_failures, |me| {
            let goal = me.m.st().mvar(g);
            me.apply_error(crate::meta::LeanThrow::ApplyAssignInstance, vec![goal], "apply: failed to assign synthesized instance".into())
        })?;
        let e = self.m.instantiate_mvars(e);
        let v = self.m.st().apps(e, &ms);
        self.m.assign(g, v);
        let unassigned: Vec<_> = ms.into_iter().filter(|&m| !self.m.is_assigned(self.mvar_id(m))).collect();
        self.append_parent_tag(g, &unassigned, &bis);
        let mut goals = self.reorder_apply_goals(&unassigned, cfg.new_goals);
        for other in self.mvars_no_delayed(e) {
            if !goals.contains(&other) { goals.push(other); }
        }
        for &goal in &goals {
            let d = self.m.mdecl(goal).clone();
            let ty = self.m.st().head_beta(d.ty);
            if d.ty != ty {
                self.m.redeclare_mvar(goal, ty, d.lctx, d.kind, d.depth, d.user_name);
            }
        }
        Ok(goals)
    }

    fn apply_error(&mut self, lean: crate::meta::LeanThrow, args: Vec<Expr>, text: String) -> Ex {
        Ex::Error(self.structured_message(text, crate::meta::Msg::Throw { lean, args }))
    }

    /// Classify direct occurrences in the declared types. Each partition retains telescope order.
    fn reorder_apply_goals(&self, ms: &[Expr], order: ApplyNewGoals) -> Goals {
        let mut goals: Goals = ms.iter().map(|&m| self.mvar_id(m)).collect();
        if order == ApplyNewGoals::All || goals.len() < 2 { return goals; }
        let mut deps = rustc_hash::FxHashSet::default();
        for &g in &goals {
            let ty = self.m.mdecl(g).ty;
            deps.extend(self.m.st_ref().expr_mvars([ty]).into_iter().filter(|&m| m != g));
        }
        let dependent: Goals = if order == ApplyNewGoals::NonDependentFirst {
            goals.iter().copied().filter(|g| deps.contains(g)).collect()
        } else { Vec::new() };
        goals.retain(|g| !deps.contains(g));
        goals.extend(dependent);
        goals
    }

    /// Lean's `findMVar?`: whether `e` itself, not what its metavariables are assigned, mentions `m`.
    fn mentions_mvar_raw(&self, e: Expr, m: u32) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !st.has_mvar(e) || !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::MVar(x) if x == m => return true,
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        false
    }

    /// Lean's `appendParentTag`: a single new goal takes the goal's tag; with several, each unassigned one that is
    /// not an instance has its own tag appended to the goal's, unless that is anonymous.
    fn append_parent_tag(&mut self, g: u32, ms: &[Expr], bis: &[BI]) {
        let parent = self.m.mdecl(g).user_name;
        if ms.len() == 1 {
            let m = self.mvar_id(ms[0]);
            self.m.set_mvar_user_name(m, parent);
            return;
        }
        if parent == Name::ANON {
            return;
        }
        for (&mv, &bi) in ms.iter().zip(bis) {
            let m = self.mvar_id(mv);
            if self.m.is_assigned(m) || bi == BI::Inst {
                continue;
            }
            let cur = self.m.mdecl(m).user_name;
            let tag = super::hygiene::append_tag(&mut self.m.st().names, parent, cur);
            self.m.set_mvar_user_name(m, tag);
        }
    }

    /// `synthAppInstances`: retry failures when a later instance can determine their inputs
    /// through its output parameters.
    fn synth_app_instances(&mut self, ms: &[Expr], bis: &[BI], synth_assigned: bool, allow_failures: bool, assignment_error: impl Fn(&mut Self) -> Ex) -> R<()> {
        let mut todo: Vec<Expr> = ms.iter().zip(bis).filter_map(|(&mv, &bi)| {
            (bi == BI::Inst && (synth_assigned || !self.m.is_assigned(self.mvar_id(mv)))).then_some(mv)
        }).collect();
        while !todo.is_empty() {
            let mut failure = None;
            let mut progress_after_failure = false;
            let mut postponed = Vec::new();
            for mv in todo {
                let ty = self.m.infer(mv)?;
                let result = match self.m.synth_instance(ty) {
                    Ok(Some(value)) => Ok(value),
                    Ok(None) | Err(Ex::Stuck) => Err(self.apply_error(crate::meta::LeanThrow::FailedToSynthesize,
                        vec![ty], format!("failed to synthesize {}", self.show(ty)))),
                    Err(ex) => Err(ex),
                };
                match result {
                    Ok(v) => {
                        if !postponed.is_empty() {
                            progress_after_failure = true;
                        }
                        if !self.m.is_def_eq(mv, v)? && !allow_failures {
                            return Err(assignment_error(self));
                        }
                    }
                    Err(ex) => {
                        failure = Some(ex);
                        postponed.push(mv);
                    }
                }
            }
            if let Some(ex) = failure {
                if !progress_after_failure {
                    return if allow_failures { Ok(()) } else { Err(ex) };
                }
            }
            todo = postponed;
        }
        Ok(())
    }

    /// `elabTermForApply`: an identifier as it resolves (`resolveId?`), otherwise the term without
    /// expected type, its instances free to wait for a later unification (`mayPostpone`).
    pub(super) fn elab_term_for_apply(&mut self, stx: &Syntax, postpone: Postpone) -> R<Expr> {
        let resolved = match stx.ident_name() {
            Some(n) => match self.resolve_name(n, stx.pre(), &[]) {
                Ok(mut cs) if cs.len() == 1 && cs[0].1.is_empty() => Some(cs.remove(0).0),
                _ => None,
            },
            None => None,
        };
        let e = match resolved {
            Some(e) => e,
            None => return self.elab_tactic_term(stx, None, postpone),
        };
        Ok(self.m.instantiate_mvars(e))
    }

    fn tac_apply(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut e = self.elab_term_for_apply(stx, Postpone::Yes)?;
        if matches!(self.m.st_ref().get(e), E::MVar(_)) {
            self.synthesize(Postpone::No)?;
            e = self.m.instantiate_mvars(e);
        }
        let new = self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Expression)?;
        self.synthesize(Postpone::No)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `apply c` for a constant `c`.
    pub(super) fn apply_const_pub(&mut self, c: Name, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let e = self.mk_const(c, &[])?;
        let new = self.apply_core_cfg(g, e, ApplyConfig::default(), crate::meta::ApplySubject::Constant)?;
        self.synthesize(Postpone::No)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `intro x y …`: one binder per name (none or `_` makes an inaccessible name).
    /// Lean's `evalIntro`: `intro` alone introduces one anonymous binder, else each argument in turn.
    pub(super) fn tac_intro(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let args = stx.arg(1);
        if args.args().is_empty() {
            let underscore = self.m.n("_");
            return self.intro_step(stx, underscore, None, goals);
        }
        for (index, arg) in args.args().iter().enumerate() {
            let span = if index == 0 { Syntax::node(self.k.null, vec![stx.arg(0), arg.clone()]) } else { arg.clone() };
            self.with_tactic_info(&span, self.k.tactic_intro, goals, |me, gs| me.with_ref(arg, |me| me.intro_arg(arg, gs)))?;
        }
        Ok(())
    }

    /// Lean's `evalIntro.evalArg`/`introStep`: an identifier or `_`, optionally type-ascribed as
    /// `(h : T)`, the type definitionally equal to the binder's, which the hypothesis then takes;
    /// `rfl` substitutes the introduced equation; any other term a pattern.
    fn intro_arg(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let (h, ty) = if t.kind() == self.k.type_ascription { (t.arg(1), t.arg(3).args().first().cloned()) } else { (t.clone(), None) };
        let underscore = self.m.n("_");
        let name = match h.ident_name() {
            Some(n) => n,
            None if h.kind() == self.k.hole => underscore,
            None => return self.intro_pattern(t, goals),
        };
        self.intro_step(&h, name, ty.as_ref(), goals)
    }

    fn intro_step(&mut self, reference: &Syntax, name: Name, ty: Option<&Syntax>, goals: &mut Goals) -> R<()> {
        let underscore = self.m.n("_");
        let subst = name == self.m.n("rfl");
        let g = self.main_goal(goals)?;
        let (xs, mut ng) = self.intro_n(g, 1, &[if subst { underscore } else { name }], false, false)?;
        goals[0] = ng;
        let mut x = xs[0];
        self.enter_goal(ng);
        if let Some(ty) = ty {
            let first_mvar = self.m.num_mvars() as u32;
            let original = self.m.fdecl(x).ty;
            let annotated = self.run_term_elab(Postpone::No, |me| {
                me.enter_goal(g);
                let annotated = me.elab_type(ty);
                me.enter_goal(ng);
                let annotated = annotated?;
                me.synthesize(Postpone::Yes)?;
                me.is_def_eq_guarded(annotated, original);
                Ok(annotated)
            })?;
            if !self.is_def_eq_guarded(annotated, original) {
                let fvar = self.m.st().fvar(x);
                let text = format!("Type mismatch: Hypothesis `{}` has type\n  {}\nbut is expected to have type\n  {}\ndue to the provided type annotation",
                    self.show(fvar), self.show(original), self.show(annotated));
                let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::IntroAnnotation, args: vec![fvar, original, annotated] };
                return Err(Ex::Error(self.structured_message(text, msg)));
            }
            let annotated = self.m.instantiate_mvars(annotated);
            let mut holes = self.m.get_mvars(annotated);
            holes.retain(|&m| m >= first_mvar);
            self.log_unassigned_and_abort(&holes)?;
            let (mapping, replaced) = self.replace_local_defeq(ng, x, annotated)?;
            if let Some(&var) = mapping.get(&x) {
                x = self.m.fvar_id(var);
            }
            ng = replaced;
            goals[0] = ng;
            self.enter_goal(ng);
        }
        let fvar = self.m.st().fvar(x);
        if subst {
            let empty = self.m.st().kv(&[]);
            let wrapped = self.m.st().mdata(empty, fvar);
            self.add_term_info(reference, wrapped, None, None, super::info_tree::Elaborator::Anonymous, false);
            ng = self.subst_eq(ng, x, Default::default())?.1;
        } else {
            self.add_local_var_info(reference, fvar);
        }
        goals[0] = ng;
        Ok(())
    }

    /// `evalArg`'s pattern case: `intro h; match @h with | t => ?_; try clear h`, `h` a fresh hygienic name, the
    /// tactic `match` as `refine no_implicit_lambda% (match …)` (`evalMatch`).
    fn intro_pattern(&mut self, t: &Syntax, goals: &mut Goals) -> R<()> {
        let name = self.macro_scoped("h");
        let h = Syntax::with_info(crate::syntax::Node::Ident(name, vec![]), t.synth_info());
        let intro = self.ds_tac_intro(h.clone());
        let discr = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), h.clone()]);
        let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::node(self.k.hole, vec![Syntax::atom("_")])]);
        let m = self.mk_match_one(discr, t.clone(), hole);
        let m = Syntax::node(self.k.tactic_match, m.args().to_vec());
        let clear = Syntax::node(self.k.tactic_clear, vec![Syntax::atom("clear"), Syntax::node(self.k.null, vec![h])]);
        let clear = Syntax::node(self.k.tactic_try, vec![Syntax::atom("try"), clear]);
        let tactic = self.ds_tactic_seq(vec![intro, m, clear]);
        self.eval_tactic(&tactic, goals)
    }

    /// `expandMatchAltsIntoMatchTactic` introduces each discriminant before matching all of them.
    fn tac_intro_match(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let alts = stx.arg(1);
        let patterns = alts.arg(0).arg(0).arg(1).arg(0);
        let mut intros = Vec::new();
        let mut discrs = Vec::new();
        for _ in patterns.args().iter().step_by(2) {
            let x = Syntax::ident(self.macro_scoped("x"));
            intros.push(self.ds_tac_intro(x.clone()));
            let d = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), x]);
            if !discrs.is_empty() { discrs.push(Syntax::atom(",")); }
            discrs.push(Syntax::node(self.k.match_discr, vec![Syntax::node(self.k.null, vec![]), d]));
        }
        let empty = Syntax::node(self.k.null, vec![]);
        intros.push(Syntax::node(self.k.tactic_match, vec![Syntax::atom("match"), empty.clone(), empty,
            Syntax::node(self.k.null, discrs), Syntax::atom("with"), alts]));
        let expanded = self.ds_tactic_seq(intros);
        self.with_macro_expansion_info(stx, &expanded, |me| me.eval_tactic(&expanded, goals))
    }

    /// Lean's `MVarId.intro`: the goal becomes `fun x => ?g'` (or `let`).
    pub(super) fn intro1(&mut self, g: u32, name: Option<Name>) -> R<u32> {
        Ok(self.intro_n(g, 1, name.as_slice(), false, false)?.1)
    }

    /// Lean's `elabRewriteConfig` (`declare_config_elab` for `Rewrite.Config`): the defaults, a whole
    /// `(config := c)`, then each `(field := v)`, `+field` or `-field`; the fields read off the values' constructors.
    /// The transparency and occurrences are set; `offsetCnstrs` and `newGoals` other than their defaults are
    /// reported as not supported.
    fn rw_config(&mut self, cfg: &Syntax) -> R<()> {
        for item in cfg.arg(0).args() {
            let it = item.arg(0);
            // The field as written, a macro's hygienic identifier included.
            let key = it.arg(1).ident_name().map(|n| {
                let n = self.m.st().names.erase_macro_scopes(n);
                self.m.st_ref().names.display(n).to_string()
            }).unwrap_or_default();
            if it.kind() == self.k.pos_config_item || it.kind() == self.k.neg_config_item {
                let on = it.kind() == self.k.pos_config_item;
                match key.as_str() {
                    "offsetCnstrs" if on => {}
                    _ => return err(format!("rw: configuration `{}{key}` not supported", if on { "+" } else { "-" })),
                }
                continue;
            }
            match key.as_str() {
                "config" => {
                    let ty = self.cnst_named("Lean.Meta.Rewrite.Config", &[]);
                    let v = self.with_synthesize(|el| el.elab_ensuring(&it.arg(3), Some(ty)))?;
                    let v = self.m.instantiate_mvars(v);
                    let v = self.m.whnf(v);
                    let (f, args) = self.m.st_ref().app_args(v);
                    let args = args.to_vec();
                    if self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string()).as_deref() != Some("Lean.Meta.Rewrite.Config.mk") || args.len() != 4 {
                        return err("rw: a configuration expected");
                    }
                    self.rw_transparency = self.transparency_value(args[0])?;
                    if !self.bool_value(args[1])? {
                        return err("rw: configuration `offsetCnstrs := false` not supported");
                    }
                    self.rw_occs = self.occs_value(args[2])?;
                    self.apply_new_goals_value(args[3])?;
                }
                "newGoals" => {
                    let ty = self.cnst_named("Lean.Meta.ApplyNewGoals", &[]);
                    let v = self.with_synthesize(|el| el.elab_ensuring(&it.arg(3), Some(ty)))?;
                    self.apply_new_goals_value(v)?;
                }
                "occs" => {
                    let ty = self.cnst_named("Lean.Meta.Occurrences", &[]);
                    let v = self.with_synthesize(|el| el.elab_ensuring(&it.arg(3), Some(ty)))?;
                    let v = self.m.instantiate_mvars(v);
                    self.rw_occs = self.occs_value(v)?;
                }
                "transparency" => {
                    let ty = self.cnst_named("Lean.Meta.TransparencyMode", &[]);
                    let v = self.with_synthesize(|el| el.elab_ensuring(&it.arg(3), Some(ty)))?;
                    let v = self.m.instantiate_mvars(v);
                    self.rw_transparency = self.transparency_value(v)?;
                }
                _ => return err(format!("rw: configuration `{key}` not supported")),
            }
        }
        Ok(())
    }

    /// The constructor name of the value `v` (up to `whnf`), and its arguments.
    fn value_ctor(&mut self, v: Expr) -> (Option<String>, Vec<Expr>) {
        let v = self.m.whnf(v);
        let (f, args) = self.m.st_ref().app_args(v);
        let args = args.to_vec();
        (self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string()), args)
    }

    fn occs_value(&mut self, v: Expr) -> R<Occs> {
        Ok(match self.value_ctor(v) {
            (Some(c), args) if c == "Lean.Meta.Occurrences.all" && args.is_empty() => Occs::All,
            (Some(c), args) if c == "Lean.Meta.Occurrences.pos" && args.len() == 1 => Occs::Pos(self.nat_list(args[0])?),
            (Some(c), args) if c == "Lean.Meta.Occurrences.neg" && args.len() == 1 => Occs::Neg(self.nat_list(args[0])?),
            _ => return err(format!("rw: occurrences expected, not {}", self.show(v))),
        })
    }

    fn transparency_value(&mut self, v: Expr) -> R<T> {
        Ok(match self.value_ctor(v).0.as_deref() {
            Some("Lean.Meta.TransparencyMode.all") => T::All,
            Some("Lean.Meta.TransparencyMode.default") => T::Default,
            Some("Lean.Meta.TransparencyMode.reducible") => T::Reducible,
            Some("Lean.Meta.TransparencyMode.instances") => T::Instances,
            Some("Lean.Meta.TransparencyMode.implicit") => T::Implicit,
            _ => return err(format!("rw: a transparency expected, not {}", self.show(v))),
        })
    }

    fn bool_value(&mut self, v: Expr) -> R<bool> {
        match self.value_ctor(v).0.as_deref() {
            Some("Bool.true") => Ok(true),
            Some("Bool.false") => Ok(false),
            _ => err("rw: a Boolean expected"),
        }
    }

    fn apply_new_goals_value(&mut self, v: Expr) -> R<ApplyNewGoals> {
        match self.value_ctor(v).0.as_deref() {
            Some("Lean.Meta.ApplyNewGoals.nonDependentFirst") => Ok(ApplyNewGoals::NonDependentFirst),
            Some("Lean.Meta.ApplyNewGoals.nonDependentOnly") => Ok(ApplyNewGoals::NonDependentOnly),
            Some("Lean.Meta.ApplyNewGoals.all") => Ok(ApplyNewGoals::All),
            _ => err("apply new-goal order expected"),
        }
    }

    /// The natural numbers of a `List Nat` value, up to `whnf`.
    fn nat_list(&mut self, mut e: Expr) -> R<Vec<u32>> {
        let mut out = Vec::new();
        loop {
            let w = self.m.whnf(e);
            let (f, args) = self.m.st_ref().app_args(w);
            let args = args.to_vec();
            let c = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c).to_string());
            match (c.as_deref(), args.len()) {
                (Some("List.nil"), 1) => return Ok(out),
                (Some("List.cons"), 3) => {
                    let n = self.m.whnf(args[1]);
                    let E::Nat(n) = self.m.st_ref().get(n) else { return err("rw: occurrence expected") };
                    out.push(n as u32);
                    e = args[2];
                }
                _ => return err("rw: a list of occurrences expected"),
            }
        }
    }

    /// Lean's `kabstract` with `occs`: the instances of `p` in `e`, counted from 1 in its traversal order,
    /// abstracted where `occs` contains their position.
    fn kabstract_occs(&mut self, e: Expr, p: Expr, occs: &Occs, off: u32, i: &mut u32) -> R<Expr> {
        if self.m.st_ref().ex.lbr(e) == 0 && self.m.head_index_args(e) == self.m.head_index_args(p) {
            let s = self.m.save();
            if self.m.is_def_eq(e, p)? {
                let n = *i;
                *i += 1;
                if occs.contains(n) {
                    return Ok(self.m.st().bvar(off));
                }
                self.m.restore(s);
            } else {
                self.m.restore(s);
            }
        }
        Ok(match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let f2 = self.kabstract_occs(f, p, occs, off, i)?;
                let a2 = self.kabstract_occs(a, p, occs, off, i)?;
                self.m.st().app(f2, a2)
            }
            E::Proj(n, j, b) => {
                let b2 = self.kabstract_occs(b, p, occs, off, i)?;
                self.m.st().mk(E::Proj(n, j, b2))
            }
            E::MData(kv, b) => {
                let b2 = self.kabstract_occs(b, p, occs, off, i)?;
                self.m.st().mdata(kv, b2)
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.kabstract_occs(t, p, occs, off, i)?;
                let v2 = self.kabstract_occs(v, p, occs, off, i)?;
                let b2 = self.kabstract_occs(b, p, occs, off + 1, i)?;
                self.m.st().mk(E::Let(n, t2, v2, b2, nd))
            }
            E::Lam(n, bi, d, b) => {
                let d2 = self.kabstract_occs(d, p, occs, off, i)?;
                let b2 = self.kabstract_occs(b, p, occs, off + 1, i)?;
                self.m.st().lam(n, bi, d2, b2)
            }
            E::Pi(n, bi, d, b) => {
                let d2 = self.kabstract_occs(d, p, occs, off, i)?;
                let b2 = self.kabstract_occs(b, p, occs, off + 1, i)?;
                self.m.st().pi(n, bi, d2, b2)
            }
            _ => e,
        })
    }

    /// Lean's `getDoHaveVars` for a `have` declaration: its name (`this` without one), or the
    /// variables of its pattern.
    fn have_decl_vars(&mut self, decl: &Syntax) -> Vec<Name> {
        let d = decl.arg(0);
        let pat = self.m.n("Lean.Parser.Term.letPatDecl");
        let hpat = self.m.n("Lean.Parser.Term.havePatDecl");
        if d.kind() == pat || d.kind() == hpat {
            let mut out = Vec::new();
            let mut stack = vec![d.arg(0)];
            while let Some(s) = stack.pop() {
                match s.ident_name() {
                    Some(n) => out.push(n),
                    None => stack.extend(s.args().iter().cloned()),
                }
            }
            return out;
        }
        let mut stack = vec![d.arg(0)];
        while let Some(s) = stack.pop() {
            if let Some(n) = s.ident_name() {
                return vec![n];
            }
            stack.extend(s.args().iter().rev().cloned());
            if s.kind() == self.k.hole {
                break;
            }
        }
        vec![self.m.n("this")]
    }

    /// `applyRfl` for `t = rel lhs rhs` other than equality: `lhs =?= rhs`, then the goal as
    /// `rel lhs lhs` closed by `apply` with a `@[refl]` lemma keyed by `rel`.
    fn apply_refl_lemma(&mut self, g: u32, t: Expr, goals: &mut Goals) -> R<()> {
        let (f, args) = self.m.st_ref().app_args(t);
        let n = args.len();
        let (lhs, rhs) = (args[n - 2], args[n - 1]);
        if !self.m.is_def_eq(lhs, rhs)? {
            return err("rfl: the two sides are not definitionally equal");
        }
        let rel = self.m.st().apps(f, &args[..n - 2]);
        let mut trie = crate::meta::discr::Trie::new();
        for (i, (_, keys)) in self.m.info().refl_lemmas.iter().enumerate() {
            trie.insert(keys, i as u32);
        }
        let cands: Vec<u32> = self.m.dt_get_match_with_extra(&trie, rel)?.into_iter().filter(|&(_, extra)| extra == 0).map(|(i, _)| i).collect();
        if cands.is_empty() {
            return err("rfl: no @[refl] lemma for the relation");
        }
        let s0 = self.save_elab();
        let ty = self.m.st().app(rel, lhs);
        let ty = self.m.st().app(ty, lhs);
        let ng = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        self.m.assign(g, ng);
        let ng = self.mvar_id(ng);
        let mut first = None;
        for i in cands {
            let lem = self.m.info().refl_lemmas[i as usize].0;
            let s = self.save_elab();
            let c = self.const_fresh(lem);
            match self.apply_core(ng, c) {
                Ok(gs) if gs.iter().all(|&h| self.m.is_assigned(h)) => {
                    goals.remove(0);
                    return Ok(());
                }
                r => {
                    if first.is_none() {
                        first = Some(r.err().unwrap_or_else(|| crate::meta::Ex::Error("rfl: unsolved goals".into())));
                    }
                }
            }
            self.restore_elab(&s);
        }
        self.restore_elab(&s0);
        Err(first.unwrap())
    }

    /// The given name, or an inaccessible one for none or `_` (Lean's `mkAuxNameImp`).
    pub(super) fn intro_name(&mut self, given: Option<Name>, binder: Name) -> Name {
        let underscore = self.m.n("_");
        match given {
            Some(n) if n != underscore => n,
            _ => self.inaccessible(binder),
        }
    }

    /// `rfl` (Lean's `MVarId.applyRfl`): the two sides unify (at the ambient transparency), then
    /// `Eq.refl`, `Iff.refl` or `HEq.refl`, or else the first `@[refl]` lemma for the relation
    /// that `apply` closes the goal with.
    /// `rfl`: its macro alternatives, the latest first (`exact Iff.rfl`, `exact HEq.rfl`, `eq_refl`), then
    /// `apply_rfl`, whose error is the one reported.
    pub(super) fn tac_rfl(&mut self, goals: &mut Goals) -> R<()> {
        for c in ["Iff.rfl", "HEq.rfl"] {
            let t = self.quoted_global(c);
            if self.backtracking(goals, |me, gs| me.tac_exact(&t, gs)).is_ok() {
                return Ok(());
            }
        }
        if self.backtracking(goals, |me, gs| me.tac_eq_refl(gs)).is_ok() {
            return Ok(());
        }
        self.tac_apply_rfl(goals)
    }

    /// `eq_refl` (`MVarId.refl` under `withAssignableSyntheticOpaque`, as capable as `exact rfl`): the target in whnf
    /// (`getType'`) an equation whose sides are definitionally equal, closed by `Eq.refl`.
    pub(super) fn tac_eq_refl(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let t = self.enter_goal(g);
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(c, us) = self.m.st_ref().get(f) else { return err("eq_refl: equality expected") };
        if c != self.m.k().eq || args.len() != 3 {
            return err("eq_refl: equality expected");
        }
        let (a, l, r) = (args[0], self.m.instantiate_mvars(args[1]), self.m.instantiate_mvars(args[2]));
        let old = self.m.cfg_mut().assign_synthetic_opaque;
        self.m.cfg_mut().assign_synthetic_opaque = true;
        let ok = self.m.is_def_eq(l, r);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        if !ok? {
            return err("eq_refl: the two sides are not definitionally equal");
        }
        let refl = self.m.n("Eq.refl");
        let refl = self.m.st().cnst_l(refl, us);
        let v = self.m.st().apps(refl, &[a, l]);
        self.m.assign(g, v);
        goals.remove(0);
        Ok(())
    }

    /// `apply_rfl` (`MVarId.applyRfl`): the target at reducible transparency, `Eq`, `Iff`, `HEq` or a relation with
    /// `@[refl]` lemmas.
    fn tac_apply_rfl(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let t = self.enter_goal(g);
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let Some(c) = self.m.st_ref().const_name(f) else { return err("rfl: not a relation") };
        let us = match self.m.st_ref().get(f) {
            E::Const(_, us) => us,
            _ => unreachable!(),
        };
        let cname = self.m.st_ref().names.display(c);
        let (refl, a, b, pre): (&str, Expr, Expr, Vec<Expr>) = match (cname.as_str(), args.len()) {
            ("Eq", 3) => ("Eq.refl", args[1], args[2], vec![args[0], args[1]]),
            ("Iff", 2) => ("Iff.refl", args[0], args[1], vec![args[0]]),
            ("HEq", 4) => ("HEq.refl", args[1], args[3], vec![args[0], args[1]]),
            _ if args.len() >= 2 => return self.apply_refl_lemma(g, t, goals),
            _ => return err(format!("rfl: no reflexivity lemma for {cname}")),
        };
        if cname == "HEq" && !self.m.is_def_eq(args[0], args[2])? {
            return err("rfl: the types differ");
        }
        if !self.approx_def_eq(a, b)? {
            return err("rfl: the two sides are not definitionally equal");
        }
        let r = self.m.n(refl);
        let r = self.m.st().cnst_l(r, us);
        let v = self.m.st().apps(r, &pre);
        self.m.assign(g, v);
        goals.remove(0);
        Ok(())
    }

    /// `constructor` (`MVarId.constructor`): apply the first constructor of the target's inductive type (the target
    /// in whnf, `getType'`) that applies.
    fn tac_constructor(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let t = self.enter_goal(g);
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf(t);
        let f = self.m.st_ref().app_fn(t);
        let E::Const(ind, us) = self.m.st_ref().get(f) else { return err("constructor: target is not an inductive type") };
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return err("constructor: target is not an inductive type");
        };
        for c in ctors {
            let s = self.m.save();
            let e = self.m.st().cnst_l(c, us);
            if let Ok(new) = self.apply_core(g, e) {
                goals.splice(0..1, new);
                return Ok(());
            }
            self.m.restore(s);
        }
        err("constructor: no constructor applies")
    }

    /// `rwa rules (at h)?` (Lean's `evalRwaCore`), on the main goal: `rewrite rules (at h)`, then the
    /// goal closed by `with_reducible rfl`, else by `assumption` (by the rewritten `h` with `at h`),
    /// then each side goal closed by `with_reducible rfl` or `assumption` where it can be.
    fn tac_rwa(&mut self, stx: &Syntax, at: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let rest: Goals = goals[1..].to_vec();
        let mut gs: Goals = vec![g];
        let h = if at {
            let Some(n) = stx.arg(3).ident_name() else { return err("rwa at: hypothesis expected") };
            Some(n)
        } else {
            None
        };
        let loc = match h {
            None => Syntax::node(self.k.null, vec![]),
            Some(_) => {
                let hyps = Syntax::node(self.k.null, vec![stx.arg(3)]);
                let l = Syntax::node(self.k.null, vec![hyps]);
                Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![Syntax::atom("at"), l])])
            }
        };
        self.tac_rewrite(&stx.arg(1), &loc, &mut gs)?;
        let reducible_rfl = |me: &mut Self, gs: &mut Goals| {
            me.backtracking(gs, |me, gs| {
                let old = me.m.transparency();
                me.m.set_transparency(T::Reducible);
                let r = me.tac_rfl(gs);
                me.m.set_transparency(old);
                r
            })
        };
        if reducible_rfl(self, &mut gs).is_err() {
            match h {
                None => self.tac_assumption(&mut gs)?,
                Some(n) => {
                    // `closeUsingFVar`.
                    let g = self.main_goal(&mut gs)?;
                    let target = self.enter_goal(g);
                    let Some((x, _)) = self.resolve_local(n) else { return err("rwa at: unknown hypothesis") };
                    let xt = self.m.infer(x)?;
                    let o = self.m.cfg_mut().assign_synthetic_opaque;
                    self.m.cfg_mut().assign_synthetic_opaque = true;
                    let ok = self.m.is_def_eq(xt, target);
                    self.m.cfg_mut().assign_synthetic_opaque = o;
                    if !ok? {
                        return err("rwa: the rewritten hypothesis does not have the target's type");
                    }
                    self.m.assign(g, x);
                    gs.remove(0);
                }
            }
        }
        // `all_goals (first | with_reducible rfl | assumption | skip)`.
        let mut out = Vec::new();
        for g in gs {
            if self.m.is_assigned(g) {
                continue;
            }
            let mut one = vec![g];
            if reducible_rfl(self, &mut one).is_err() {
                let _ = self.backtracking(&mut one, |me, gs| me.tac_assumption(gs));
            }
            out.extend(one.into_iter().filter(|&g| !self.m.is_assigned(g)));
        }
        out.extend(rest);
        *goals = out;
        Ok(())
    }

    /// `get_elem_tactic`: `first | done | assumption | get_elem_tactic_extensible | fail`.
    fn tac_get_elem(&mut self, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        if goals.is_empty() || self.backtracking(goals, |me, gs| me.tac_assumption(gs)).is_ok() {
            return Ok(());
        }
        self.backtracking(goals, |me, gs| me.get_elem_extensible(gs)).or_else(|_| err("failed to prove index is valid"))
    }

    /// `get_elem_tactic_extensible`: the polymorphic range extension when imported, then the Fin rule,
    /// `trivial`, `simp +arith; done`, and `omega`.
    fn get_elem_extensible(&mut self, goals: &mut Goals) -> R<()> {
        let range = self.m.n("Init.Data.Range.Polymorphic.GetElemTactic");
        if self.m.visible_module_named(range) && self.backtracking(goals, |me, gs| me.get_elem_range(gs)).is_ok() {
            return Ok(());
        }
        // `apply lemma ‹_› (by second)` (`apply lemma; assumption; second`): the membership helpers of
        // `Init.Data.Range.Polymorphic.Basic` (`trivial`) and `Init.Data.Range.Basic` (`rfl`).
        let helper = |me: &mut Self, gs: &mut Goals, lemma: &str, rfl: bool| {
            let g = me.main_goal(gs)?;
            let mut main = vec![g];
            let lemma = me.m.n(lemma);
            me.apply_const_pub(lemma, &mut main)?;
            me.tac_assumption(&mut main)?;
            if rfl { me.tac_rfl(&mut main)? } else { me.tac_trivial(&mut main)? }
            me.prune(&mut main);
            if !main.is_empty() {
                return err("get_elem_tactic: goals left");
            }
            gs.remove(0);
            Ok(())
        };
        let poly = self.m.n("Init.Data.Range.Polymorphic.Basic");
        if self.m.visible_module_named(poly) {
            for lemma in ["Std.Rco.Internal.get_elem_helper_upper_open", "Std.Roo.Internal.get_elem_helper_upper_open", "Std.Rio.Internal.get_elem_helper_upper_open"] {
                if self.backtracking(goals, |me, gs| helper(me, gs, lemma, false)).is_ok() {
                    return Ok(());
                }
            }
        }
        let legacy = self.m.n("Init.Data.Range.Basic");
        if self.m.visible_module_named(legacy) && self.backtracking(goals, |me, gs| helper(me, gs, "Membership.get_elem_helper", true)).is_ok() {
            return Ok(());
        }
        let fin_rule = |me: &mut Self, gs: &mut Goals| {
            let g = me.main_goal(gs)?;
            let mut main = vec![g];
            let lemma = me.m.n("Fin.val_lt_of_le");
            let old = me.m.transparency();
            me.m.set_transparency(T::Reducible);
            let r = me.apply_const_pub(lemma, &mut main);
            me.m.set_transparency(old);
            r?;
            me.get_elem_extensible(&mut main)?;
            me.prune(&mut main);
            if !main.is_empty() {
                return err("get_elem_tactic: goals left");
            }
            gs.remove(0);
            Ok(())
        };
        if self.backtracking(goals, fin_rule).is_ok() {
            return Ok(());
        }
        if self.backtracking(goals, |me, gs| me.tac_trivial(gs)).is_ok() {
            return Ok(());
        }
        let simp_arith = |me: &mut Self, gs: &mut Goals| {
            let g = me.main_goal(gs)?;
            let none = Syntax::node(me.k.null, vec![]);
            let mut ctx = me.simp_ctx(false, &none, &none, super::simp_args::SimpKind::Simp)?;
            ctx.cfg.arith = true;
            let mut main = vec![g];
            me.simp_location(&mut ctx, &none, &mut main)?;
            me.prune(&mut main);
            if !main.is_empty() {
                return err("simp +arith left a goal");
            }
            gs.remove(0);
            Ok(())
        };
        if self.backtracking(goals, simp_arith).is_ok() {
            return Ok(());
        }
        self.backtracking(goals, |me, gs| me.tac_omega(gs))
    }

    /// `Init.Data.Range.Polymorphic.GetElemTactic`'s extension: range membership rewrites, `Vector.size`
    /// and slice sizes, followed by `omega`.
    fn get_elem_range(&mut self, goals: &mut Goals) -> R<()> {
        let mut main = vec![self.main_goal(goals)?];
        let none = Syntax::node(self.k.null, vec![]);
        let wildcard = Syntax::node(self.k.tactic_location_wildcard, vec![Syntax::atom("*")]);
        let loc = Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![Syntax::atom("at"), wildcard])]);
        for range in ["Rcc", "Rco", "Rci", "Roc", "Roo", "Roi", "Ric", "Rio", "Rii"] {
            let c = self.m.n(&format!("Std.{range}.mem_iff"));
            let id = Syntax::of_node(crate::syntax::Node::Ident(c, vec![crate::syntax::Pre::Decl(c, vec![])]));
            let rule = Syntax::node(self.k.null, vec![none.clone(), id]);
            let rules = Syntax::node(self.k.null, vec![Syntax::atom("["), Syntax::node(self.k.null, vec![rule]), Syntax::atom("]")]);
            let rw = Syntax::node(self.k.tactic_rw, vec![Syntax::atom("rw"), none.clone(), rules, loc.clone()]);
            let _ = self.backtracking(&mut main, |me, gs| me.eval_tactic(&rw, gs));
        }
        let lemma_args = |me: &mut Self, names: &[&str]| {
            let lemmas = names.iter().map(|name| {
                let c = me.m.n(name);
                let id = Syntax::of_node(crate::syntax::Node::Ident(c, vec![crate::syntax::Pre::Decl(c, vec![])]));
                Syntax::node(me.k.simp_lemma, vec![none.clone(), none.clone(), id])
            }).collect();
            Syntax::node(me.k.null, vec![Syntax::atom("["), Syntax::node(me.k.null, lemmas), Syntax::atom("]")])
        };
        let dsimp_args = lemma_args(self, &["Vector.size"]);
        let field = Syntax::ident(self.m.n("zetaDelta"));
        let config = Syntax::node(self.k.pos_config_item, vec![Syntax::atom("+"), field]);
        let config = Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![Syntax::node(self.k.null, vec![config])])]);
        let only = Syntax::node(self.k.null, vec![Syntax::atom("only")]);
        let dsimp = Syntax::node(self.k.tactic_dsimp, vec![Syntax::atom("dsimp"), config, none.clone(), only.clone(), dsimp_args, loc.clone()]);
        let _ = self.backtracking(&mut main, |me, gs| me.tac_dsimp(&dsimp, gs));
        let simp_args = lemma_args(self, &[
            "Array.size_mkSlice_rco", "Array.size_mkSlice_rcc", "Array.size_mkSlice_rci",
            "Array.size_mkSlice_roo", "Array.size_mkSlice_roc", "Array.size_mkSlice_roi",
            "Array.size_mkSlice_rio", "Array.size_mkSlice_ric", "Array.size_mkSlice_rii",
        ]);
        let simp = Syntax::node(self.k.tactic_simp, vec![Syntax::atom("simp"), none.clone(), none.clone(), only, simp_args, none]);
        let _ = self.backtracking(&mut main, |me, gs| me.tac_simp(&simp, gs));
        let omega = Syntax::node(self.k.tactic_omega, vec![Syntax::atom("omega")]);
        self.eval_tactic(&omega, &mut main)?;
        goals.splice(0..1, main);
        Ok(())
    }

    fn tac_assumption(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        // `evalAssumption` allows solving synthetic opaque goals introduced by a preceding tactic.
        let old = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
        let result = self.assumption(g);
        self.m.cfg_mut().assign_synthetic_opaque = old;
        result?;
        goals.remove(0);
        Ok(())
    }

    /// `MVarId.assumption` uses the caller's unification configuration.
    pub(super) fn assumption(&mut self, g: u32) -> R<()> {
        let saved_ctx = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (lctx, ty) = (decl.lctx, decl.ty);
        self.m.set_lctx(lctx);
        let result = (|| {
            if !self.m.is_assigned(g) && let Some(hyp) = self.local_of_type(ty)? {
                self.m.assign(g, hyp);
                return Ok(());
            }
            let goal = self.m.st().mvar(g);
            let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::AssumptionFailed, args: vec![goal] };
            Err(Ex::Error(self.structured_message("Tactic `assumption` failed".into(), msg)))
        })();
        self.m.set_lctx(saved_ctx);
        result
    }

    /// `· tacs`: run on the main goal alone, which must be solved.
    /// `closeUsingOrAdmit (evalTactic seq)`.
    fn tac_focus(&mut self, seq: &Syntax, goals: &mut Goals) -> R<()> {
        self.close_using_or_admit(goals, |me, gs| me.eval_tactic(seq, gs))
    }

    /// `rewrite [rules] (at loc)?`: each rule in turn, at each location (Lean's `withRWRulesSeq`
    /// and `withLocation`).
    fn tac_rewrite(&mut self, rules: &Syntax, loc: &Syntax, goals: &mut Goals) -> R<()> {
        self.with_rw_rules(rules, goals, |me, rule, symm, gs| me.rewrite_at(rule, symm, loc, gs))
    }

    /// Lean's `withRWRulesSeq`: `one` on each rule of `rules` in turn, a definition's name by the
    /// first of its equation lemmas that succeeds.
    pub(super) fn with_rw_rules(&mut self, rules: &Syntax, goals: &mut Goals, mut one: impl FnMut(&mut Self, Rule, bool, &mut Goals) -> R<()>) -> R<()> {
        let rs: Vec<Syntax> = rules.arg(1).args().iter().filter(|r| r.atom_val().is_none()).cloned().collect();
        for r in rs {
            let symm = r.arg(0).nargs() > 0;
            let term = r.arg(1);
            // A definition's name rewrites with its equation lemmas, the first that applies.
            if let Some(eqns) = self.rw_equations(&term)? {
                let mut last = err("rewrite: no equation applies");
                for eqn in eqns {
                    let s = self.save_elab();
                    let mut gs = goals.clone();
                    last = one(self, Rule::Term(eqn), symm, &mut gs);
                    if last.is_ok() {
                        *goals = gs;
                        break;
                    }
                    self.restore_elab(&s);
                }
                last?;
                continue;
            }
            one(self, Rule::Stx(&term), symm, goals)?;
        }
        Ok(())
    }

    /// Lean's `getEqnsFor?` for the rule `stx`, when it names a definition: its equation lemmas.
    fn rw_equations(&mut self, stx: &Syntax) -> R<Option<Vec<Expr>>> {
        let Some(n) = stx.ident_name() else { return Ok(None) };
        if self.resolve_local(n).is_some() {
            return Ok(None);
        }
        let Ok(cs) = self.resolve_name(n, stx.pre(), &[]) else { return Ok(None) };
        let [(f, fields)] = cs.as_slice() else { return Ok(None) };
        if !fields.is_empty() {
            return Ok(None);
        }
        let E::Const(c, _) = self.m.st_ref().get(*f) else { return Ok(None) };
        let Some(eqns) = self.eqns_for(c)? else { return Ok(None) };
        let mut out = Vec::new();
        for eq in eqns {
            let k = self.m.find(eq).expect("a realized equation lemma").lparams.len();
            let us = self.fresh_levels(k);
            out.push(self.m.st().cnst(eq, &us));
        }
        Ok(Some(out))
    }

    /// Lean's `expandOptLocation` on an optional `location`: `None` for `at *`, else the
    /// hypotheses and whether the target is a location (no `at`, or a `⊢` among the hypotheses).
    pub(super) fn expand_location(&self, loc: &Syntax) -> Option<(Vec<Syntax>, bool)> {
        if loc.nargs() == 0 {
            return Some((Vec::new(), true));
        }
        let l = loc.arg(0).arg(1);
        if l.kind() == self.k.tactic_location_wildcard {
            return None;
        }
        let list = l.arg(0);
        let all = list.args();
        let hyps: Vec<Syntax> = all.iter().filter(|h| h.kind() != self.k.tactic_location_type).cloned().collect();
        let target = hyps.len() < all.len();
        Some((hyps, target))
    }

    /// One rule at `loc` (the target if empty).
    fn rewrite_at(&mut self, rule: Rule, symm: bool, loc: &Syntax, goals: &mut Goals) -> R<()> {
        {
            let Some((hyps, target)) = self.expand_location(loc) else {
                // Lean's `withLocation` at `*`: the target, then every hypothesis from the last.
                let mut worked = self.backtracking(goals, |me, gs| me.rewrite_target(rule, symm, gs)).is_ok();
                let Ok(g) = self.main_goal(goals) else { return Ok(()) };
                self.enter_goal(g);
                for x in self.m.ctx_fvars(self.m.lctx()).into_iter().rev() {
                    worked |= self
                        .backtracking(goals, |me, gs| {
                            let g = me.main_goal(gs)?;
                            me.enter_goal(g);
                            if !me.m.ctx_fvars(me.m.lctx()).contains(&x) {
                                return err("rewrite: hypothesis replaced");
                            }
                            me.rewrite_hyp(rule, symm, x, gs)
                        })
                        .is_ok();
                }
                if !worked {
                    return err("rewrite: did not find instance of the pattern in the current goal");
                }
                return Ok(());
            };
            for h in &hyps {
                let g = self.main_goal(goals)?;
                self.enter_goal(g);
                let Some(n) = h.ident_name() else { return err("rewrite at: hypothesis expected") };
                let Some((x, _)) = self.resolve_local(n) else { return err("rewrite at: unknown hypothesis") };
                let x = self.m.fvar_id(x);
                self.rewrite_hyp(rule, symm, x, goals)?;
            }
            if target {
                self.rewrite_target(rule, symm, goals)?;
            }
        }
        Ok(())
    }

    /// The rewrite of `e` by the equation `stx` (Lean's `MVarId.rewrite`): the new term, the proof of
    /// `e = eNew`, and the new goals.
    pub(super) fn rewrite_core(&mut self, e: Expr, rule: Rule, symm: bool) -> R<(Expr, Expr, Goals)> {
        // `elabRewrite`: only metavariables made from here on are new goals.
        let mark = self.m.num_mvars() as u32;
        let heq_in = match rule {
            Rule::Stx(stx) => self.elab_tactic_term(stx, None, Postpone::Yes)?,
            Rule::Term(t) => t,
        };
        let heq_in = self.m.instantiate_mvars(heq_in);
        let ht = self.m.infer(heq_in)?;
        let ht = self.m.instantiate_mvars(ht);
        let n = self.expected_num_args(ht).0;
        let (ms, bis, ht) = self.meta_telescope(ht, n);
        let mut heq = self.m.st().apps(heq_in, &ms);
        let mut ht = ht;
        // `Iff` rewrites through `propext`.
        let (f, args) = self.m.st_ref().app_args(ht);
        let iff = self.m.n("Iff");
        if self.m.st_ref().is_const_of(f, iff) && args.len() == 2 {
            let (a, b) = (args[0], args[1]);
            let pe = self.m.n("propext");
            let pe = self.m.st().cnst(pe, &[]);
            heq = self.m.st().apps(pe, &[a, b, heq]);
            ht = self.mk_eq(a, b)?;
        }
        // `matchEq?`: the type itself, else its `whnf`.
        let eqn = self.m.n("Eq");
        let is_eq = |me: &Self, t: Expr| {
            let (f, args) = me.m.st_ref().app_args(t);
            me.m.st_ref().is_const_of(f, eqn) && args.len() == 3
        };
        let ht_w = if is_eq(self, ht) { ht } else { self.m.whnf(ht) };
        let (f, args) = self.m.st_ref().app_args(ht_w);
        if !self.m.st_ref().is_const_of(f, eqn) || args.len() != 3 {
            return err(format!("rewrite: equality or iff proof expected: {}", self.show(ht)));
        }
        let (alpha, mut lhs, mut rhs) = (args[0], args[1], args[2]);
        if symm {
            // `mkEqSymm` on the equation as matched (its type may be one whose `whnf` is the equation).
            let u = self.m.get_level(alpha)?;
            heq = self.mk_const_app("Eq.symm", &[u], &[alpha, lhs, rhs, heq]);
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let lf = self.m.st_ref().app_fn(lhs);
        if matches!(self.m.st_ref().get(lf), E::MVar(_)) {
            return err("rewrite: the pattern is a metavariable");
        }
        let e = self.m.instantiate_mvars(e);
        let rt = self.rw_transparency;
        let abst = match self.rw_occs.clone() {
            Occs::All => self.m.with_transparency(rt, |m| m.kabstract(e, lhs))?,
            occs => {
                let old = self.m.transparency();
                self.m.set_transparency(rt);
                let mut i = 1;
                let r = self.kabstract_occs(e, lhs, &occs, 0, &mut i);
                self.m.set_transparency(old);
                r?
            }
        };
        if self.m.st_ref().ex.lbr(abst) == 0 {
            return err(format!("rewrite: did not find an occurrence of {} in {}", self.show(lhs), self.show(e)));
        }
        let e_new = self.m.st().instantiate1(abst, rhs);
        let e_new = self.m.instantiate_mvars(e_new);
        let ety = self.m.infer(e)?;
        let a_name = self.m.n("_a");
        let motive = self.m.st().lam(a_name, BI::Default, alpha, abst);
        if !self.m.is_type_correct(motive) {
            return err("rewrite: motive is not type correct");
        }
        let saved = self.m.lctx();
        let a = self.m.push_local(a_name, alpha, None, BI::Default, false);
        let body = self.m.st().instantiate1(abst, a);
        let bt = self.m.infer(body);
        let dep_ok = match bt {
            Ok(bt) => self.m.is_def_eq(bt, ety)?,
            Err(_) => false,
        };
        self.m.set_lctx(saved);
        if !dep_ok {
            return err("rewrite: motive is dependent");
        }
        let u1 = self.m.get_level(alpha)?;
        let u2 = self.m.get_level(ety)?;
        let ca = self.m.n("congrArg");
        let ca = self.m.st().cnst(ca, &[u1, u2]);
        let prf = self.m.st().apps(ca, &[alpha, ety, lhs, rhs, motive, heq]);
        // `postprocessAppMVars`: instance arguments unification left unassigned are synthesized
        // (`tactic.skipAssignedInstances`).
        self.synth_app_instances(&ms, &bis, false, false, |_| Ex::error("rewrite: failed to assign synthesized instance"))?;
        let mut new: Goals = ms.iter().map(|&m| self.mvar_id(m)).filter(|&m| !self.m.is_assigned(m)).collect();
        for m in self.mvars_no_delayed(heq_in) {
            if !new.contains(&m) {
                new.push(m);
            }
        }
        new.retain(|&m| m >= mark);
        Ok((e_new, prf, new))
    }

    /// Lean's `finishElabRewrite`: the new goals left unassigned, a proof goal made synthetic opaque (a fresh one of
    /// its type standing for it), so that later unification assigns other metavariables to it rather than it.
    fn finish_rewrite_goals(&mut self, new: Goals) -> R<Goals> {
        let mut out = Vec::new();
        for m in new {
            if self.m.is_assigned(m) {
                continue;
            }
            let d = self.m.mdecl(m);
            let (ty, lctx, kind) = (d.ty, d.lctx, d.kind);
            if kind == MKind::SyntheticOpaque {
                out.push(m);
                continue;
            }
            let saved = self.m.lctx();
            self.m.set_lctx(lctx);
            let ng = self.m.is_prop(ty).then(|| self.new_goal_of(m, ty));
            self.m.set_lctx(saved);
            match ng {
                Some(ng) => {
                    self.m.assign(m, ng);
                    out.push(self.mvar_id(ng));
                }
                None => out.push(m),
            }
        }
        Ok(out)
    }

    pub(super) fn rewrite_target(&mut self, rule: Rule, symm: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let (t_new, prf, new) = self.with_synthesize(|el| el.rewrite_core(target, rule, symm))?;
        let new = self.finish_rewrite_goals(new)?;
        self.replace_target_eq(g, target, t_new, prf, new, goals)
    }

    /// Lean's `replaceTargetEq`'s value: `Eq.mpr target t_new (id (target = t_new) prf) ng`, the proof under
    /// `mkExpectedTypeHint`.
    pub(super) fn eq_mpr_hinted(&mut self, target: Expr, t_new: Expr, prf: Expr, ng: Expr) -> R<Expr> {
        let u = self.m.get_level(target)?;
        let eq = self.mk_eq(target, t_new)?;
        let prf = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, prf]);
        Ok(self.mk_const_app("Eq.mpr", &[u], &[target, t_new, prf, ng]))
    }

    /// Lean's `replaceTargetEq` on the main goal `g`: `Eq.mpr prf ?g'` with `prf : target = t_new`,
    /// then the goals `new`.
    pub(super) fn replace_target_eq(&mut self, g: u32, target: Expr, t_new: Expr, prf: Expr, new: Goals, goals: &mut Goals) -> R<()> {
        let ng = self.new_goal_of(g, t_new);
        let v = self.eq_mpr_hinted(target, t_new, prf, ng)?;
        self.m.assign(g, v);
        let mut gs = vec![self.mvar_id(ng)];
        gs.extend(new);
        goals.splice(0..1, gs);
        Ok(())
    }

    /// Rewrite hypothesis `x`: the goal continues with `x` replaced by a hypothesis of the new type,
    /// `Eq.mp prf x`.
    pub(super) fn rewrite_hyp(&mut self, rule: Rule, symm: bool, x: u32, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let xty = self.m.fdecl(x).ty;
        let (t_new, prf, new) = self.with_synthesize(|el| el.rewrite_core(xty, rule, symm))?;
        let new = self.finish_rewrite_goals(new)?;
        self.replace_hyp_eq(g, x, t_new, prf, new, goals)
    }

    /// Lean's `replaceLocalDecl` on the main goal `g`: hypothesis `x` replaced by `Eq.mp prf x` with
    /// `prf : type of x = t_new`, then the goals `new`.
    pub(super) fn replace_hyp_eq(&mut self, g: u32, x: u32, t_new: Expr, prf: Expr, new: Goals, goals: &mut Goals) -> R<()> {
        let t_new = self.m.instantiate_mvars(t_new);
        let (xname, xty) = {
            let d = self.m.fdecl(x);
            (d.name, d.ty)
        };
        let u = self.m.get_level(xty)?;
        let mp = self.m.n("Eq.mp");
        let mp = self.m.st().cnst(mp, &[u]);
        let xe = self.m.st().fvar(x);
        let hv = self.m.st().apps(mp, &[xty, t_new, prf, xe]);
        let lctx = self.m.lctx();
        // `assertAfter'`: insert after the last local the type or its metavariables' contexts mention.
        let all = self.m.ctx_fvars(lctx);
        let mut at = all.iter().position(|&y| y == x).expect("the hypothesis is in the goal's context");
        let mvars = self.m.collect_mvars(t_new);
        let mut deps = self.fvars_of(t_new);
        for mv in mvars {
            deps.extend(self.m.ctx_fvars(self.m.mdecl(mv).lctx));
        }
        for (i, &y) in all.iter().enumerate().skip(at + 1) {
            if deps.contains(&y) {
                at = i;
            }
        }
        // `assertAfter` reverts the suffix, retaining ordinary lets even when unused, then introduces it again.
        let (reverted, ng) = self.revert_clearing_aux(g, &all[at + 1..], true)?;
        let ng = self.assert_hyp(ng, xname, t_new, hv)?;
        let (_, ng) = self.intro_n(ng, 1, &[], false, true)?;
        let (_, ng) = self.intro_n(ng, reverted.len(), &[], false, true)?;
        self.enter_goal(ng);
        let ng = self.try_clear(ng, x);
        let mut gs = vec![ng];
        gs.extend(new);
        goals.splice(0..1, gs);
        Ok(())
    }

    pub(in crate::elab) fn mk_eq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let eq = self.m.n("Eq");
        let eq = self.m.st().cnst(eq, &[u]);
        Ok(self.m.st().apps(eq, &[t, a, b]))
    }
}

/// A rewrite rule: syntax to elaborate, or a term.
#[derive(Clone, Copy)]
pub(super) enum Rule<'a> {
    Stx(&'a Syntax),
    Term(Expr),
}

/// Lean's `Occurrences`: which instances of a pattern, counted from 1, a rewrite abstracts.
#[derive(Clone, Debug)]
pub(super) enum Occs {
    All,
    Pos(Vec<u32>),
    Neg(Vec<u32>),
}

impl Occs {
    fn contains(&self, i: u32) -> bool {
        match self {
            Occs::All => true,
            Occs::Pos(v) => v.contains(&i),
            Occs::Neg(v) => !v.contains(&i),
        }
    }
}

#[cfg(test)]
mod apply_tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::{ApplySubject, Meta}};

    #[test]
    fn tactic_entry_instantiates_local_declarations_without_changing_other_goals() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let one = el.m.st.lv.one();
        let sort = el.m.st.sort(one);
        let missing = el.m.new_mvar(sort, MKind::Natural);
        let a = el.m.n("A");
        let aux_name = el.m.n("example.helper");
        let local = el.m.push_local_raw(a, missing, None, BI::Default);
        let original = el.m.fvar_id(local);
        el.aux_rec_decls.push((original, aux_name));
        let value = el.m.new_mvar(missing, MKind::Natural);
        let h = el.m.push_local(Name::ANON, missing, Some(value), BI::Implicit, true);
        let original_ctx = el.m.lctx();
        let selected = el.m.new_mvar(local, MKind::SyntheticOpaque);
        let sibling = el.m.new_mvar(local, MKind::SyntheticOpaque);
        let g = el.mvar_id(selected);
        el.m.assign(el.mvar_id(missing), prop);
        el.m.assign(el.mvar_id(value), local);
        let saved = el.m.save();
        el.m.instantiate_mvar_decl_mvars(g);
        let d = el.m.mdecl(g);
        let (ctx, target) = (d.lctx, d.ty);
        let locals = el.m.ctx_fvars(ctx);
        assert_eq!(locals.len(), 2);
        assert_eq!(el.m.fdecl(locals[0]).ty, prop);
        assert_eq!(el.aux_rec_name(locals[0]), Some(aux_name));
        assert_eq!(el.m.st.fvar_root(locals[0]), original);
        assert_eq!(el.m.fvar_id(target), locals[0]);
        assert_eq!(el.m.fdecl(locals[1]).ty, prop);
        assert_eq!(el.m.fdecl(locals[1]).val, Some(target));
        assert!(el.m.fdecl(locals[1]).nondep);
        assert_eq!(el.m.fdecl(locals[1]).bi, BI::Implicit);
        assert_eq!(el.m.mdecl(el.mvar_id(sibling)).lctx, original_ctx);
        assert_eq!(el.m.fdecl(el.m.fvar_id(h)).val, Some(value));

        // A tactic's result returns to the declaration that closes its section parameters.
        el.m.set_lctx(original_ctx);
        let old_h = el.m.fvar_id(h);
        let refined_h = el.m.st.fvar(locals[1]);
        let uses = el.used_vars(&[original, old_h], &[refined_h, target]);
        assert_eq!(uses, vec![old_h, original]);
        let ordered: Vec<_> = [original, old_h].into_iter().filter(|x| uses.contains(x)).collect();
        let closed = el.m.mk_binding(true, &ordered, refined_h, false).unwrap();
        assert!(!el.m.st.has_fvar(closed));
        el.m.restore(saved);
        assert_eq!(el.m.mdecl(g).lctx, original_ctx);
        assert_eq!(el.m.mdecl(g).ty, local);
    }

    #[test]
    fn checked_assignment_translates_local_declarations_between_goal_contexts() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let sort = m.st.prop();
        let ty = m.new_type_mvar();
        let local = m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let outer = m.new_mvar(sort, MKind::SyntheticOpaque);
        let inner = m.new_mvar(sort, MKind::SyntheticOpaque);
        let (E::MVar(ty_id), E::MVar(outer), E::MVar(inner)) = (m.st.get(ty), m.st.get(outer), m.st.get(inner)) else { unreachable!() };
        m.assign(ty_id, sort);
        m.instantiate_mvar_decl_mvars(inner);
        let inner_ctx = m.mdecl(inner).lctx;
        let id = m.ctx_fvars(inner_ctx)[0];
        let version = m.st.fvar(id);
        assert_ne!(local, version);
        let pending_outer = m.st.mvar(outer);
        let pending_inner = m.st.mvar(inner);
        assert_eq!(m.check_assignment(inner, &[], pending_outer).unwrap(), Some(pending_outer));
        assert_eq!(m.check_assignment(outer, &[], pending_inner).unwrap(), Some(pending_inner));
        assert!(m.is_def_eq(local, version).unwrap());
        assert!(m.st.contains_fvar(local, id));
        let original = m.fvar_id(local);
        assert!(m.st.contains_fvar(version, original));
        let unrelated = m.push_local_raw(Name::ANON, sort, None, BI::Default);
        assert!(!m.checked_assign(inner, unrelated).unwrap());
        assert!(m.checked_assign(inner, local).unwrap());
        assert_eq!(m.assignment(inner), Some(version));
        assert!(m.checked_assign(outer, version).unwrap());
        assert_eq!(m.assignment(outer), Some(local));
        assert_eq!(m.instantiate_mvars(pending_inner), local);
        m.set_lctx(inner_ctx);
        assert_eq!(m.instantiate_mvars(pending_inner), version);
        assert_eq!(m.instantiate_mvars(pending_outer), version);
    }

    #[test]
    fn apply_n_restores_the_caller_context_and_checks_existing_assignments() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let outer = el.m.lctx();
        let prop = el.m.st.prop();
        let ty = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let proof = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(ty, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        el.m.set_lctx(outer);
        assert!(el.apply_n(g, proof, 1, false).is_err());
        assert_eq!(el.m.lctx(), outer);
        assert!(el.m.assignment(g).is_none());
        assert!(el.apply_n(g, proof, 0, false).unwrap().is_empty());
        assert_eq!(el.m.lctx(), outer);
        assert!(el.apply_n(g, ty, 0, true).is_err());
        assert_eq!(el.m.assignment(g), Some(proof));
        assert_eq!(el.m.lctx(), outer);
    }

    #[test]
    fn apply_preserves_telescope_order_within_each_dependency_partition() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let target = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let a = el.m.n("A");
        let h = el.m.n("h");
        let k = el.m.n("k");
        let previous = el.m.st.bvar(0);
        let tail = el.m.st.pi(k, BI::Default, prop, target);
        let tail = el.m.st.pi(h, BI::Default, previous, tail);
        let ty = el.m.st.pi(a, BI::Implicit, prop, tail);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        for (new_goals, expected) in [
            (ApplyNewGoals::NonDependentFirst, vec![h, k, a]),
            (ApplyNewGoals::NonDependentOnly, vec![h, k]),
            (ApplyNewGoals::All, vec![a, h, k]),
        ] {
            let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
            let g = el.mvar_id(goal);
            let cfg = ApplyConfig { new_goals, ..Default::default() };
            let result = el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap();
            assert_eq!(result.iter().map(|&id| el.m.mdecl(id).user_name).collect::<Vec<_>>(), expected);
            assert!(el.m.is_assigned(g));
        }
    }

    #[test]
    fn apply_can_return_unsynthesized_instances_and_skip_assigned_ones() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let target = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let binder = el.m.n("inst");
        let ty = el.m.st.pi(binder, BI::Inst, prop, target);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        assert!(el.apply_core(g, f).is_err());
        let cfg = ApplyConfig { allow_synth_failures: true, ..Default::default() };
        let goals = el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap();
        assert_eq!(goals.len(), 1);
        assert_eq!(el.m.mdecl(goals[0]).kind, MKind::Synthetic);
        let dependent = el.m.st.bvar(0);
        let ty = el.m.st.pi(binder, BI::Inst, prop, dependent);
        let f = el.m.push_local(Name::ANON, ty, None, BI::Default, false);
        let goal = el.m.new_mvar(target, MKind::SyntheticOpaque);
        let g = el.mvar_id(goal);
        let cfg = ApplyConfig { synth_assigned_instances: false, ..Default::default() };
        assert!(el.apply_core_cfg(g, f, cfg, ApplySubject::Term).unwrap().is_empty());
    }
}

#[cfg(test)]
mod tactic_term_tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn tactic_terms_synthesize_ambient_problems_and_restore_recovery() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let prop = el.m.st.prop();
        let p = el.m.push_local(Name::ANON, prop, None, BI::Default, false);
        let hole = el.m.new_mvar(prop, MKind::Synthetic);
        let id = el.mvar_id(hole);
        el.register(id, SynthKind::Coe { e: p, expected: prop });

        el.without_recover(|el| {
            el.run_term_elab(Postpone::No, |el| {
                assert!(!el.err_to_sorry);
                assert!(el.pending.contains(&id));
                Ok(())
            }).unwrap();
            assert!(el.pending.is_empty());
            assert!(!el.synth.contains_key(&id));
            assert_eq!(el.m.assignment(id), Some(p));
            assert!(el.err_to_sorry);
            let result: R<()> = el.run_term_elab(Postpone::No, |el| {
                assert!(!el.err_to_sorry);
                Err(Ex::Abort)
            });
            assert!(matches!(result, Err(Ex::Abort)));
            assert!(el.err_to_sorry);
        });
        assert!(el.tactic_recover);

        el.err_to_sorry = false;
        el.run_term_elab(Postpone::Yes, |el| {
            assert!(!el.err_to_sorry);
            Ok(())
        }).unwrap();
        assert!(!el.err_to_sorry);
    }
}
