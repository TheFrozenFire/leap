import Proof.Inductive.RestoreBinderPrefix
import Proof.Inductive.RestorationReading

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The saved binder handle reads as its specified typed local. -/
theorem BinderReading.reads {terms environment locals context handle binder}
    (reading : BinderReading terms environment locals context handle binder) :
    ExprReads terms environment locals handle binder.expr := by
  obtain ⟨var, typeHandle, value, id, node, assigned, entry, type⟩ := reading
  simpa only [Local.expr, id] using ExprReads.free node assigned

/-- Restoration of one mathematical body at any readable representation preserves parser storage, the full term-store invariant, and existing readings. -/
def BodyRestorationAt (nested : inductive.Nested) (recmap : Slice (U32 × U32))
    (m : Restoration) (locals : U32 → Option ConLeche.Expr) (expr : ConLeche.Expr) : Prop :=
  ∀ before after handle result,
    RestorationReading before.t before.env locals nested recmap m →
    Terms.StoreInvariant before.t before.env locals →
    ExprReads before.t before.env locals handle expr →
    inductive.Nested.restore nested before handle recmap = ok (.Ok result, after) →
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, ExprReads after.t before.env locals result restored ∧ Restores m expr restored

/-- The expression-level contract for every source body in a saved restoration substitution. -/
def BodyRestoration (nested : inductive.Nested) (recmap : Slice (U32 × U32))
    (m : Restoration) (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∀ expr, BodyRestorationAt nested recmap m locals expr

/-- Opening saved global parameters, restoring the body, and closing those same parameters establishes the complete binder-restoration relation with the input's exact binder kind. -/
theorem restore_binders_refines {locals nested recmap before handle out after expr m}
    (bodyRestoration : BodyRestoration nested recmap m locals)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (hr : ExprReads before.t before.env locals handle expr)
    (h : inductive.Nested.restore_binders nested before handle recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ result, ExprReads after.t before.env locals out result ∧ RestoresBinders m expr result := by
  obtain ⟨types, agreement⟩ := model.closingTypes
  have binders := model.parameters
  have hi := model.names
  have bounded := model.bounded
  have parameters : List.Forall₂ (ExprReads before.t before.env locals)
      nested.params.val (arguments m.parameters) := by
    change List.Forall₂ _ _ (m.parameters.map Local.expr)
    exact List.forall₂_map_right_iff.mpr (binders.imp fun _ _ reading => reading.reads)
  obtain ⟨opened, openedHandle, body, restored, restoredHandle,
    openedFrame, openingGrowth, openedInvariant, opening, openedRead, restoreCall, bindCall⟩ :=
    restore_binders_opening hw hr parameters h
  have openedEnvironment : opened.env = before.env := by rw [openedFrame]
  obtain ⟨restoredFrame, restoredInvariant, restorationGrowth, result, resultRead, restoration⟩ :=
    bodyRestoration body opened restored openedHandle restoredHandle
      (by simpa only [openedEnvironment] using model.mono openingGrowth)
      (by simpa only [openedEnvironment] using openedInvariant)
      (by simpa only [openedEnvironment] using openedRead) restoreCall
  have restoredEnvironment : restored.env = before.env := by rw [restoredFrame, openedEnvironment]
  have restorationGrowth : ReadingExtends opened.t restored.t before.env before.env := by
    simpa only [openedEnvironment] using restorationGrowth
  have bodyGrowth := Terms.readingExtends_trans openingGrowth restorationGrowth
  obtain ⟨finalFrame, finalInvariant, closingGrowth, finalRead⟩ := nested_bind_spec types
    (by simpa only [restoredEnvironment] using hi)
    (by simpa only [openedEnvironment, restoredEnvironment] using restoredInvariant)
    (by simpa only [openedEnvironment, restoredEnvironment] using resultRead)
    bounded
    (by simpa only [restoredEnvironment] using binders.imp (fun _ _ r => r.mono bodyGrowth))
    agreement bindCall
  have finalShape : after = {before with t := after.t, checks := after.checks} := by
    rw [finalFrame, restoredFrame, openedFrame]
  refine ⟨finalShape, ?_, ?_,
    (if (match expr with | .lam _ _ => true | _ => false) then
      bindLambda m.parameters result else bindPi m.parameters result),
    ?_, body, result, opening, restoration, ?_⟩
  · simpa only [restoredEnvironment] using finalInvariant
  · exact Terms.readingExtends_trans bodyGrowth (by simpa only [restoredEnvironment] using closingGrowth)
  · cases expr <;> simpa only [restoredEnvironment, ↓reduceIte, Bool.false_eq_true] using finalRead
  · cases expr <;> rfl

end Kernel.Proof.Inductive
