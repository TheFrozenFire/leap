import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Levels.Parameters

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

private def SyntaxGrowth (before after : scope_backend.Storage) : Prop :=
  arenaData before.nodes <+: arenaData after.nodes ∧
  arenaData before.meta <+: arenaData after.meta ∧
  (ArenaWF before.nodes → ArenaWF after.nodes ∧
    ((arenaData before.nodes).length ≤ U32.max → (arenaData after.nodes).length ≤ U32.max))

private instance : Terms.TermEffectRules (fun before after => SyntaxGrowth before.scope after.scope) where
  refl := fun _ => ⟨List.prefix_refl _, List.prefix_refl _, fun hw => ⟨hw, fun bound => bound⟩⟩
  trans := fun first second => ⟨first.1.trans second.1, first.2.1.trans second.2.1,
    fun hw => ⟨(second.2.2 (first.2.2 hw).1).1,
      fun bound => (second.2.2 (first.2.2 hw).1).2 ((first.2.2 hw).2 bound)⟩⟩
  node := fun run => ⟨(Terms.node_prefix run).1, (Terms.node_prefix run).2.1,
    fun hw => ⟨Terms.public_node_arena_wf hw run, fun bound => Terms.node_count_bound hw bound run⟩⟩
  level := by
    intro before level parameters levels result after run
    unfold term.Terms.subst_level at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨List.prefix_refl _, List.prefix_refl _, fun hw => ⟨hw, fun bound => bound⟩⟩

private theorem evalLevels_hasFvar (valuation : ConLeche.Name → Nat) (expression : ConLeche.Expr) :
    (Terms.evalLevels valuation expression).hasFvar = expression.hasFvar := by
  induction expression <;> simp_all [Terms.evalLevels, ConLeche.Expr.hasFvar]

private theorem instantiate_hasFvar (parameters : List ConLeche.Name) (levels : List ConLeche.Level)
    (expression : ConLeche.Expr) :
    (expression.instantiateLevelParams parameters levels).hasFvar = expression.hasFvar := by
  induction expression <;> simp_all [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.hasFvar]

private theorem locallyScoped_of_hasFvar {expression : ConLeche.Expr} (bound : Nat)
    (closed : expression.hasFvar = false) : LocallyScoped bound expression := by
  induction expression <;> simp_all [ConLeche.Expr.hasFvar, LocallyScoped]

/-- Constructor universe specialization preserves the checker invariant and keeps the exact target reading up to universe normalization. No instantiated inference derivation is asserted. -/
theorem constructorState_instantiate_levels {names before body parameters levels result terms expression keys universes}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (reading : ExprReads before.en.t before.en.env noLocals body expression)
    (parameterReadings : Levels.ParamsRead before.en.env.name_keys parameters.val keys)
    (levelReadings : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels) levels.val universes)
    (run : term.Terms.instantiate_levels before.en.t body parameters levels = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      Terms.EvalExprReads terms before.en.env (localTypes target.context) result
        (expression.instantiateLevelParams keys universes) := by
  have ambientRead : ExprReads before.en.t before.en.env state.ambient.assignment body expression :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  have closed := Terms.ExprReads.noLocals_hasFvar reading
  have stored := state.store.instantiate_levels injectiveNames ambientRead closed parameterReadings levelReadings run
  obtain ⟨_, growth, _, actual, actualRead, equivalent⟩ := Terms.instantiate_levels_of_memo injectiveNames
    state.store.terms state.store.instances ambientRead closed parameterReadings levelReadings run
  obtain ⟨nodes, metadata, bound⟩ := Terms.instantiate_levels_scope_effect
    (R := SyntaxGrowth) run
  have levelPrefix := prefix_of_arenaExtends growth.levels
  obtain ⟨extension, invariant⟩ := inv_withTerms gate state.invariant nodes metadata levelPrefix stored.terms
    ((bound state.store.terms.nodes).2 state.invariant.termStore.choose_spec.2.2.2.2)
  have actualClosed : actual.hasFvar = false := by
    rw [← evalLevels_hasFvar (fun _ => 0) actual, equivalent (fun _ => 0),
      evalLevels_hasFvar, instantiate_hasFvar]
    exact closed
  let target : ConstructorState names {en := {before.en with t := terms}} :=
    ⟨worldWithTerms state.world before.en terms, state.ghost, state.frame, state.context,
      state.ambient, invariant, stored, localContextReads_mono state.telescope growth⟩
  exact ⟨target, ⟨rfl, nodes, levelPrefix, extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩, rfl, rfl, rfl,
    actual, state.ambient.active_reads actualRead (locallyScoped_of_hasFvar _ actualClosed), equivalent⟩

/-- The signature's formal universe construction preserves the checker state and records one readable parameter level per declaration parameter. -/
theorem constructorState_param_levels {names before parameters result terms keys}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (parameterReadings : Levels.ParamsRead before.en.env.name_keys parameters.val keys)
    (run : term.Terms.param_levels before.en.t parameters = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      List.Forall₂ (LevelReads before.en.env.name_keys terms.u.levels) result.val (keys.map .param) := by
  unfold term.Terms.param_levels at run
  obtain ⟨⟨levels, universes⟩, construction, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨wellformed, growth, readings⟩ := Levels.param_levels_spec state.store.terms.levels parameterReadings construction
  have stored := state.store.levels wellformed growth
  have levelPrefix := prefix_of_arenaExtends growth
  obtain ⟨extension, invariant⟩ := inv_withLevels (t' := {before.en.t with u := universes}) gate state.invariant rfl levelPrefix stored.terms
  let target : ConstructorState names {en := {before.en with t := {before.en.t with u := universes}}} :=
    ⟨worldWithLevels state.world before.en _, state.ghost, state.frame, state.context,
      state.ambient, invariant, stored,
      localContextReads_mono state.telescope ⟨.refl _, growth, .refl _⟩⟩
  exact ⟨target, ⟨rfl, List.prefix_refl _, levelPrefix, extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩,
    rfl, rfl, rfl, readings⟩

end Kernel.Proof.Inductive
