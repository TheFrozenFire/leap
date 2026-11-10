import Proof.Inductive.RestoreListRefinement
import Proof.Inductive.RestoreConstants
import Proof.Inductive.ArgumentSlices

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The mapped-recursor continuation rebuilds the renamed head and restores every argument in order. -/
noncomputable def restoreRecursorApplication (nested : inductive.Nested) (before : parse.Input)
    (recmap : Slice (U32 × U32)) (newName : U32)
    (us : expr_ast.universe_args.UniverseArgs) (args : small_args.Arguments) :
    Result (core.result.Result U32 error_ast.Error × parse.Input) := do
  let levels ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
  let (head, terms) ← term.Terms.constant before.t newName levels
  let values ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
  let (verdict, middle) ← inductive.Nested.restore_all nested {before with t := terms} values recmap
  match verdict with
  | .Ok restored =>
    let (result, terms') ← term.Terms.apps middle.t head restored.deref
    ok (.Ok result, {middle with t := terms'})
  | .Err error => ok (.Err error, middle)

/-- A mapped recursor application retains its universe instance and has the exact renamed head and pointwise restored arguments. -/
theorem restore_recursor_application_refines {locals nested recmap m before after result newName us args old new levels xs}
    (children : ∀ expr ∈ xs, BodyRestorationAt nested recmap m locals expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (wf : Terms.ArgsWF args)
    (nameRead : CNameReads before.env newName new)
    (renameMember : (old, new) ∈ m.recursors)
    (levelsRead : List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) (universeIds us) levels)
    (argumentReads : List.Forall₂ (ExprReads before.t before.env locals) (Terms.argsData args) xs)
    (h : restoreRecursorApplication nested before recmap newName us args = ok (.Ok result, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, ExprReads after.t before.env locals result restored ∧
      Restores m (apps (.const old levels) xs) restored := by
  unfold restoreRecursorApplication at h
  obtain ⟨levelSlice, viewLevels, h⟩ := bind_eq_ok h
  obtain ⟨⟨head, terms⟩, constantCall, h⟩ := bind_eq_ok h
  obtain ⟨invariant1, growth1, headRead⟩ := constant_reading model.names hw nameRead
    (by simpa only [Terms.universe_args_slice viewLevels] using levelsRead) constantCall
  obtain ⟨values, viewArgs, h⟩ := bind_eq_ok h
  obtain ⟨⟨verdict, middle⟩, restoreCall, h⟩ := bind_eq_ok h
  cases verdict with
  | Err error => simp at h
  | Ok restored =>
    obtain ⟨frame, invariant2, growth2, ys, restoredArgs, resultReads⟩ := restore_all_refines (before := {before with t := terms}) (after := middle) (out := restored) children
      (model.mono growth1) invariant1
      (by simpa only [arguments_slice wf viewArgs] using argumentReads.imp (fun _ _ r => r.mono growth1)) restoreCall
    have environment : middle.env = before.env := by rw [frame]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨final, terms'⟩, application, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have headRead' : ExprReads middle.t middle.env locals head (.const new levels) := by
      simpa only [environment] using headRead.mono growth2
    have resultReads' : List.Forall₂ (ExprReads middle.t middle.env locals) restored.deref.val ys := by
      simpa only [environment, alloc.vec.Vec.deref, Slice.from_val] using resultReads
    have invariant2' : Terms.StoreInvariant middle.t middle.env locals := by simpa only [environment] using invariant2
    obtain ⟨growth3, finalRead⟩ := Terms.apps_spec invariant2'.terms headRead' resultReads' application
    refine ⟨?_, ?_, ?_, _, ?_, .recursor renameMember restoredArgs⟩
    · rw [frame]
    · simpa only [environment] using invariant2'.apps
        (by simpa only [environment] using model.names) headRead' resultReads' application
    · exact Terms.readingExtends_trans growth1 (Terms.readingExtends_trans growth2
        (by simpa only [environment] using growth3))
    · simpa only [environment, apps] using finalRead

end Kernel.Proof.Inductive
