import Proof.Inductive.ConcreteConstructorTelescope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Pure application construction preserves the complete checker state and its exact active reading. It changes syntax storage and keeps the ghost, frame and active context fixed. -/
theorem constructorState_app {names before function argument result terms functionExpr argumentExpr}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (functionRead : ExprReads before.en.t before.en.env (localTypes state.context) function functionExpr)
    (argumentRead : ExprReads before.en.t before.en.env (localTypes state.context) argument argumentExpr)
    (run : term.Terms.app before.en.t function argument = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      ExprReads terms before.en.env (localTypes target.context) result (.app functionExpr argumentExpr) := by
  have stored := state.store.node injectiveNames
    (.app (state.ambient.reads functionRead) (state.ambient.reads argumentRead)) run
  obtain ⟨nodes, metadata, universes⟩ := Terms.node_prefix run
  obtain ⟨extension, invariant⟩ := inv_withTerms gate state.invariant nodes metadata
    (by rw [universes]) stored.terms
    (Terms.node_count_bound (state.invariant.termStore.choose_spec.1.nodes) state.invariant.termStore.choose_spec.2.2.2.2 run)
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  let target : ConstructorState names {en := {before.en with t := terms}} :=
    ⟨worldWithTerms state.world before.en terms, state.ghost, state.frame, state.context,
      state.ambient, invariant, stored, localContextReads_mono state.telescope growth⟩
  exact ⟨target, ⟨rfl, nodes, by rw [universes], extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩,
    rfl, rfl, rfl, (Terms.node_spec state.store.terms.nodes (.app functionRead argumentRead) run).2⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The executable application loop preserves the source invariant and constructs its exact left-associated syntax without an evaluator call. -/
theorem constructorState_apps_loop {names} (gate : Needs.NativeTermsFrame) :
    ∀ iter terms function result finalTerms functionExpr arguments (engine : nbe.Engine),
      term.Terms.apps_loop iter terms function = ok (result, finalTerms) →
      ∀ state : ConstructorState names {en := {engine with t := terms}},
      Levels.NamesInjective engine.env.name_keys →
      ExprReads terms engine.env (localTypes state.context) function functionExpr →
      List.Forall₂ (ExprReads terms engine.env (localTypes state.context)) (iter.slice.val.drop iter.i) arguments →
      ∃ target : ConstructorState names {en := {engine with t := finalTerms}},
        ConstructorStateExtension state target ∧ target.context = state.context ∧
        target.ghost = state.ghost ∧ target.frame = state.frame ∧
        ExprReads finalTerms engine.env (localTypes target.context) result (arguments.foldl ConLeche.Expr.app functionExpr) := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter terms function result finalTerms functionExpr arguments engine run state injectiveNames functionRead argumentsRead
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining U32 _ _ _ step
  dsimp only [NextRemaining] at remaining
  cases item with
  | none =>
    cases Result.ok_injective run
    rw [remaining] at argumentsRead
    cases argumentsRead
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, TermsWorldExtends.refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, rfl, rfl, rfl, functionRead⟩
  | some argument =>
    rw [remaining] at argumentsRead
    cases argumentsRead with
    | cons argumentRead tailRead =>
      obtain ⟨⟨applied, nextTerms⟩, application, run⟩ := bind_eq_ok run
      obtain ⟨current, firstGrowth, context, ghost, frame, appliedRead⟩ :=
        constructorState_app gate state injectiveNames functionRead argumentRead application
      obtain ⟨target, tailGrowth, finalContext, finalGhost, finalFrame, resultRead⟩ :=
        ih _ _ _ _ _ _ _ engine run current injectiveNames appliedRead
          (tailRead.imp (fun _ _ reading => firstGrowth.expr reading))
      exact ⟨target, firstGrowth.trans tailGrowth, finalContext.trans context, finalGhost.trans ghost,
        finalFrame.trans frame, resultRead⟩

/-- Application-spine construction supplies the next full-inference checkpoint from the preceding actual checker state. -/
theorem constructorState_apps {names before function arguments result terms functionExpr expressions}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (functionRead : ExprReads before.en.t before.en.env (localTypes state.context) function functionExpr)
    (argumentReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) arguments.val expressions)
    (run : term.Terms.apps before.en.t function arguments = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      ExprReads terms before.en.env (localTypes target.context) result (expressions.foldl ConLeche.Expr.app functionExpr) := by
  unfold term.Terms.apps at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  exact constructorState_apps_loop gate _ _ _ _ _ _ _ before.en run state injectiveNames functionRead argumentReadings

end Kernel.Proof.Inductive
