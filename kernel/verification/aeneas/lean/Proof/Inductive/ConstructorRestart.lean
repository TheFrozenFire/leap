import Proof.Inductive.CheckerWorldMatching
import Proof.Inductive.ConstructorState
import Proof.Inductive.CheckerPhaseBounds
import Proof.Inductive.SavedLocalInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Recreating a checker over its retained store and restoring its raw telescope establishes the complete readable constructor state. The new context has no evaluated locals; the saved source telescope supplies all declaration roots and scopes. -/
theorem constructorState_restart {names before params checker parameters}
    (state : ConstructorState names before)
    (contexts : StoreContextBounds state.ghost before.en.s)
    (catalog : ScopeCatalogBounds state.ghost before.en.s)
    (scopes : StoreScopeBoundsBT before.en.s)
    (known : nbe.Known.new before.en.env = ok state.world.known)
    (universes : List.Forall₂ (CNameReads before.en.env) params.val parameters)
    (created : check.Checker.new before.en.t before.en.env before.en.s params = ok checker) :
    ∃ target : ConstructorState names {en := {checker.en with locals := before.en.locals}},
      target.world = state.world ∧ target.context = state.context ∧
      target.ghost = issueCheckerScope state.ghost checker.en.scope.val parameters ∧
      target.frame = {checkerInitialFrame checker.en parameters with termLocals := before.en.locals.val} ∧
      CheckerPhaseBounds target.ghost checker.en.s := by
  have bounds := (CheckerPhaseBounds.mk contexts catalog scopes).checker_new state.invariant
    (parameters := parameters) created
  have initial := checker_new_reused_world_inv state.invariant contexts catalog scopes known universes created
  have restored := checker_restore_saved_frame_inv state.invariant initial
    (TermsWorldExtends.refl state.world before.en.t before.en.env).toWorldExtends
    created before.en.locals rfl
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  refine ⟨⟨state.world, _, _, state.context, state.ambient, restored, ?_, ?_⟩, rfl, rfl, rfl, rfl, bounds⟩
  · simpa only [termsEq, envEq] using state.store
  · simpa only [termsEq, envEq] using state.telescope

/-- A fresh checker phase can discard its active raw telescope while keeping the arena assignment and every reused-store invariant. -/
theorem constructorState_fresh {names before params checker parameters}
    (state : ConstructorState names before)
    (contexts : StoreContextBounds state.ghost before.en.s)
    (catalog : ScopeCatalogBounds state.ghost before.en.s)
    (scopes : StoreScopeBoundsBT before.en.s)
    (known : nbe.Known.new before.en.env = ok state.world.known)
    (universes : List.Forall₂ (CNameReads before.en.env) params.val parameters)
    (created : check.Checker.new before.en.t before.en.env before.en.s params = ok checker) :
    ∃ target : ConstructorState names checker,
      target.world = state.world ∧ target.context = [] ∧
      target.ghost = issueCheckerScope state.ghost checker.en.scope.val parameters ∧
      target.frame = checkerInitialFrame checker.en parameters ∧
      CheckerPhaseBounds target.ghost checker.en.s := by
  have bounds := (CheckerPhaseBounds.mk contexts catalog scopes).checker_new state.invariant
    (parameters := parameters) created
  have initial := checker_new_reused_world_inv state.invariant contexts catalog scopes known universes created
  obtain ⟨store, telescope⟩ := checker_new_ambient state.ambient state.store created
  exact ⟨⟨state.world, _, _, [], state.ambient.empty, initial, store, telescope⟩, rfl, rfl, rfl, rfl, bounds⟩

end Kernel.Proof.Inductive
