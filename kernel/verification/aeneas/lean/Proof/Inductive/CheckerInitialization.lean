import Proof.Inductive.CheckerCreation
import Proof.Nbe.NeedsBT
import Proof.Nbe.SemanticSpec

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- A fresh checker's frame has its issued checking scope and context, its formal universe parameters, and no term locals. -/
def checkerInitialFrame (engine : nbe.Engine) (parameters : List ConLeche.Name) : Ctx where
  depth := 0
  params := parameters
  scope := engine.scope.val
  locals := fun _ => none
  context := engine.s.context.val
  termLocals := []

/-- An empty checker frame has no semantic local-readiness obligations. -/
theorem checkerInitialFrame_sat {V : Type v} [ConLeche.SetTheory V]
    (W : World) (R : Reading V) (engine : nbe.Engine) (parameters : List ConLeche.Name) (θ : Valuation V) :
    FrameSat W R (checkerInitialFrame engine parameters) θ := by
  intro index declaration absent
  cases absent

/-- The fresh logical frame matches a newly created checker. The only local-cache requirement is absence of entries tagged with its newly issued context. -/
theorem checker_new_frameMatches {terms environment store params checker W names parameters}
    (created : check.Checker.new terms environment store params = ok checker)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters)
    (fresh : ∀ index ty value, Kernel.Model.FiniteMap.lookup checker.en.s.local_ids.contents
      (checker.en.s.context, index, ty, value) = none) :
    FrameMatches W names (checkerInitialFrame checker.en parameters) checker.en := by
  obtain ⟨_, environmentEq, paramsEq, empty, depth, _⟩ := checker_new_shape created
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [checkerInitialFrame, depth]
  · simpa only [environmentEq, paramsEq, checkerInitialFrame] using universes
  · intro index declaration absent
    cases absent
  · intro index declaration absent
    cases absent
  · intro index ty value handle found
    rw [fresh index ty value] at found
    cases found
  · exact empty.symm
  · intro index declaration absent
    cases absent

/-- Checker creation selects an ordinary issued checking scope from the store's scope table or a fresh scope. Incrementing its local-context tag leaves that table unchanged. -/
theorem checker_new_scope_bounds {terms environment store params checker}
    (bounds : StoreScopeBoundsBT store)
    (created : check.Checker.new terms environment store params = ok checker) :
    0 < checker.en.scope.val ∧ checker.en.scope.val < anyScope := by
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  have scopes : middle.scopes = store.scopes := by
    unfold nbe.Store.new_local_context at context
    obtain ⟨tag, _, context⟩ := bind_eq_ok context
    cases Result.ok_injective context
    rfl
  simp only [lift, bind_ok] at created
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  exact engine_new_scope_boundsBT (by simpa only [StoreScopeBoundsBT, scopes] using bounds) call

end Kernel.Proof.Inductive
