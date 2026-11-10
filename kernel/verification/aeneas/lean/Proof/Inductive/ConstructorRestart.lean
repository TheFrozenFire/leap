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

/-- A reused checker restores the parameter telescope saved before later
constructor fields were allocated. The retained source invariant supplies
the saved declaration scopes and roots; the current state supplies the
reused-store bounds and the whole arena invariant. -/
theorem constructorState_restart_saved
    {names savedChecker before params checker parameters}
    (saved : ConstructorState names savedChecker)
    (current : ConstructorState names before)
    (bounds : CheckerPhaseBounds current.ghost before.en.s)
    (extension : WorldExtends saved.world current.world)
    (growth : ReadingExtends savedChecker.en.t before.en.t savedChecker.en.env before.en.env)
    (known : nbe.Known.new before.en.env = ok current.world.known)
    (universes : List.Forall₂ (CNameReads before.en.env) params.val parameters)
    (created : check.Checker.new before.en.t before.en.env before.en.s params = ok checker) :
    ∃ target : ConstructorState names {en := {checker.en with locals := savedChecker.en.locals}},
      target.world = current.world ∧ target.context = saved.context ∧
      target.ghost = issueCheckerScope current.ghost checker.en.scope.val parameters ∧
      target.frame = {checkerInitialFrame checker.en parameters with termLocals := savedChecker.en.locals.val} ∧
      CheckerPhaseBounds target.ghost checker.en.s := by
  have issued := bounds.checker_new current.invariant (parameters := parameters) created
  have initial := checker_new_reused_world_inv current.invariant
    bounds.contexts bounds.catalog bounds.scopes known universes created
  have restored := checker_restore_saved_frame_inv saved.invariant initial extension
    created savedChecker.en.locals rfl
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  refine ⟨⟨current.world, _, _, saved.context, saved.ambient, restored, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, issued⟩
  · rw [termsEq, envEq]
    exact current.store.rebind (fun index => ⟨saved.ambient.types index, rfl⟩)
  · rw [termsEq, envEq]
    exact localContextReads_mono saved.telescope growth

end Kernel.Proof.Inductive
