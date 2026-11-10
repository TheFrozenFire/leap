import Proof.Terms.NodePrefix
import Proof.Terms.EngineEffects
import Proof.Terms.IndexBound
import Proof.Inductive.AppendTermInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def ScopeArenaPrefix (before after : scope_backend.Storage) : Prop :=
  arenaData before.nodes <+: arenaData after.nodes ∧ arenaData before.meta <+: arenaData after.meta

private instance : Terms.EffectRules ScopeArenaPrefix where
  refl := fun _ => ⟨List.prefix_refl _, List.prefix_refl _⟩
  trans := fun first second => ⟨first.1.trans second.1, first.2.trans second.2⟩
  intern := by
    intro before shape out call
    cases shape with
    | Rigid key =>
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
      simp only [lift, bind_ok] at call
      obtain ⟨old, _, call⟩ := bind_eq_ok call
      cases old with
      | none => cases Result.ok_injective call; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
      | some node =>
        obtain ⟨rigid, _, call⟩ := bind_eq_ok call
        cases rigid <;> cases Result.ok_injective call <;> exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    | Bound _ | App _ _ | Proj _ _ _ | Let _ _ _ =>
      simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
        scope_backend.make_node, bind_ok] at call
      exact Terms.storage_node_prefix (by intro i; simp) call
    | Bind kind _ _ =>
      cases kind <;>
        simp only [scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern,
          scope_backend.make_node, bind_ok, Bool.false_eq_true, ↓reduceIte] at call
      all_goals exact Terms.storage_node_prefix (by intro i; simp) call

private theorem save_subst_prefix {before after body value depth result}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst before body value depth result = ok after) :
    Terms.Effect ScopeArenaPrefix before after := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨⟨List.prefix_refl _, List.prefix_refl _⟩⟩
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨⟨List.prefix_refl _, List.prefix_refl _⟩⟩

private theorem save_block_prefix {before after body depth result}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block before body depth result = ok after) :
    Terms.Effect ScopeArenaPrefix before after := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨⟨List.prefix_refl _, List.prefix_refl _⟩⟩

private theorem set_arguments_prefix {before after values}
    (call : scope_backend.Storage.set_arguments before values = ok after) : ScopeArenaPrefix before after := by
  unfold scope_backend.Storage.set_arguments at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨same, _, call⟩ := bind_eq_ok call
  cases same with
  | true => cases Result.ok_injective call; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | false =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩

private theorem many_prefix {before values body out}
    (call : scope_backend.Storage.many before body values = ok out) : ScopeArenaPrefix before out.2 := by
  unfold scope_backend.Storage.many at call
  obtain ⟨empty, _, call⟩ := bind_eq_ok call
  cases empty with
  | true => cases Result.ok_injective call; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | false =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact (Terms.subst_effect save_subst_prefix _ _ _ _ _ call).holds
      · obtain ⟨next, arguments, call⟩ := bind_eq_ok call
        have tail := (Terms.block_effect save_block_prefix _ _ _ _ call).holds
        have first := set_arguments_prefix arguments
        exact ⟨first.1.trans tail.1, first.2.trans tail.2⟩

/-- Simultaneous source substitution appends both syntax arenas and keeps universe storage, including its single-argument fast path. -/
theorem subst_many_prefix {before after body values result}
    (call : term.Terms.subst_many before body values = ok (result, after)) :
    arenaData before.scope.nodes <+: arenaData after.scope.nodes ∧
      arenaData before.scope.meta <+: arenaData after.scope.meta ∧ after.u = before.u := by
  unfold term.Terms.subst_many term.scope_adapter.many at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    unfold term.scope_adapter.single scope_backend.Storage.single at call
    obtain ⟨⟨_, next⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have growth := (Terms.subst_effect save_subst_prefix _ _ _ _ _ substitution).holds
    exact ⟨growth.1, growth.2, rfl⟩
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, next⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have growth := many_prefix substitution
    exact ⟨growth.1, growth.2, rfl⟩

/-- An actual simultaneous source substitution preserves the full evaluator invariant and complete term-store invariant in the appended syntax world. -/
theorem checker_subst_many_inv {W G Δ names} {before : check.Checker}
    {body values result terms assignment expression expressions}
    (gate : Needs.NativeTermsFrame)
    (invariant : Nbe.Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (arguments : List.Forall₂ (ExprReads before.en.t before.en.env assignment) values.val expressions)
    (call : term.Terms.subst_many before.en.t body values = ok (result, terms)) :
    Nbe.TermsWorldExtends W (worldWithTerms W before.en terms) before.en.t terms before.en.env ∧
      Nbe.Inv (worldWithTerms W before.en terms) G Δ names {before.en with t := terms} ∧
      Terms.StoreInvariant terms before.en.env assignment ∧
      ExprReads terms before.en.env assignment result (Terms.instantiateMany expressions 0 expression) := by
  obtain ⟨nodes, metadata, universes⟩ := subst_many_prefix call
  have bound := Terms.subst_many_count_bound (invariant.termStore.choose_spec.1.nodes) invariant.termStore.choose_spec.2.2.2.2 call
  have preserved := store.subst_many source arguments call
  obtain ⟨extension, valid⟩ := inv_withTerms gate invariant nodes metadata
    (by rw [universes]) preserved.terms bound
  have resultRead := (Terms.subst_many_of_memo store.terms store.scopes.block store.scopes.subst source arguments call).2.2
  exact ⟨extension, valid, preserved, resultRead⟩

/-- Single substitution appends source nodes and metadata and retains universe storage. -/
theorem subst_prefix {before after body value result}
    (call : term.Terms.subst before body value = ok (result, after)) :
    arenaData before.scope.nodes <+: arenaData after.scope.nodes ∧
      arenaData before.scope.meta <+: arenaData after.scope.meta ∧ after.u = before.u := by
  unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single scope_backend.Storage.single at call
  obtain ⟨⟨out, next⟩, substitution, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have growth := (Terms.subst_effect save_subst_prefix _ _ _ _ _ substitution).holds
  exact ⟨growth.1, growth.2, rfl⟩

/-- The actual single substitution used by positivity checking preserves the full evaluator and term-store invariants and records its lifted mathematical reading. -/
theorem checker_subst_inv {W G Δ names} {before : check.Checker}
    {body value result terms assignment expression argument}
    (gate : Needs.NativeTermsFrame)
    (invariant : Nbe.Inv W G Δ names before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (input : ExprReads before.en.t before.en.env assignment value argument)
    (call : term.Terms.subst before.en.t body value = ok (result, terms)) :
    Nbe.TermsWorldExtends W (worldWithTerms W before.en terms) before.en.t terms before.en.env ∧
      Nbe.Inv (worldWithTerms W before.en terms) G Δ names {before.en with t := terms} ∧
      Terms.StoreInvariant terms before.en.env assignment ∧
      ExprReads terms before.en.env assignment result (expression.instantiate1Lift argument 0) := by
  obtain ⟨nodes, metadata, universes⟩ := subst_prefix call
  have bound : (arenaData terms.scope.nodes).length ≤ U32.max :=
    Terms.subst_at_count_bound (invariant.termStore.choose_spec.1.nodes)
      invariant.termStore.choose_spec.2.2.2.2 call
  have preserved := store.subst_at source input call
  obtain ⟨extension, valid⟩ := inv_withTerms gate invariant nodes metadata
    (by rw [universes]) preserved.terms bound
  have resultRead := (Terms.terms_subst_of_memo store.terms store.scopes.subst source input call).2.2.2
  exact ⟨extension, valid, preserved, resultRead⟩

end Kernel.Proof.Inductive
