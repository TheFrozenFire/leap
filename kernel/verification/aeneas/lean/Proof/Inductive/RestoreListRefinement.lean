import Proof.Inductive.RestoreBinderRefinement
import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Restoring the remaining argument list preserves the accumulated prefix, restores every argument in order, and retains the complete term-store invariant. -/
theorem restore_all_loop_refines {locals nested recmap m}
    (iter : core.slice.iter.Iter U32) (before : parse.Input) (acc : alloc.vec.Vec U32)
    (out : alloc.vec.Vec U32) (after : parse.Input) (xs accumulated : List ConLeche.Expr)
    (bodyRestoration : ∀ expr ∈ xs, BodyRestorationAt nested recmap m locals expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (inputs : List.Forall₂ (ExprReads before.t before.env locals) (iter.slice.val.drop iter.i) xs)
    (prefixRead : List.Forall₂ (ExprReads before.t before.env locals) acc.val accumulated)
    (h : inductive.Nested.restore_all_loop recmap iter nested before acc = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, List.Forall₂ (Restores m) xs restored ∧
      List.Forall₂ (ExprReads after.t before.env locals) out.val (accumulated ++ restored) := by
  unfold inductive.Nested.restore_all_loop at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next available =>
    change iter.i < iter.slice.val.length at available
    rw [List.drop_eq_getElem_cons available] at inputs
    cases inputs with
    | cons first rest =>
      rename_i original remaining
      simp only [bind_ok] at h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict, middle⟩, call, h⟩ := bind_eq_ok h
      cases verdict with
      | Err error => simp at h
      | Ok result =>
        obtain ⟨middleFrame, middleInvariant, firstGrowth, restored, resultRead, firstRestoration⟩ :=
          bodyRestoration _ (by simp) before middle _ result model hw first call
        have middleEnvironment : middle.env = before.env := by rw [middleFrame]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨nextAcc, push, h⟩ := bind_eq_ok h
        have pushed := Levels.vec_push_val push
        obtain ⟨finalFrame, finalInvariant, tailGrowth, results, tailRestoration, resultsRead⟩ :=
          restore_all_loop_refines _ middle nextAcc out after remaining (accumulated ++ [restored])
            (fun expr member => bodyRestoration expr (by simp [member]))
            (by simpa only [middleEnvironment] using model.mono firstGrowth)
            (by simpa only [middleEnvironment] using middleInvariant)
            (by simpa only [middleEnvironment] using rest.imp (fun _ _ r => r.mono firstGrowth))
            (by
              rw [pushed]
              simpa only [middleEnvironment] using List.rel_append
                (prefixRead.imp (fun _ _ r => r.mono firstGrowth)) (List.Forall₂.cons resultRead .nil)) h
        refine ⟨?_, ?_, ?_, restored :: results, .cons firstRestoration tailRestoration, ?_⟩
        · rw [finalFrame, middleFrame]
        · simpa only [middleEnvironment] using finalInvariant
        · exact Terms.readingExtends_trans firstGrowth (by simpa only [middleEnvironment] using tailGrowth)
        · simpa only [middleEnvironment, List.append_assoc, List.singleton_append] using resultsRead
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have exhausted : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr exhausted] at inputs
    cases inputs
    exact ⟨rfl, hw, Terms.readingExtends_refl _ _, [], .nil, by simpa using prefixRead⟩
termination_by iter.slice.val.length - iter.i
decreasing_by omega

/-- The public argument-restoration helper returns exact expression readings related pointwise to every original argument. -/
theorem restore_all_refines {locals nested recmap m before out after args xs}
    (bodyRestoration : ∀ expr ∈ xs, BodyRestorationAt nested recmap m locals expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (inputs : List.Forall₂ (ExprReads before.t before.env locals) args.val xs)
    (h : inductive.Nested.restore_all nested before args recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, List.Forall₂ (Restores m) xs restored ∧
      List.Forall₂ (ExprReads after.t before.env locals) out.val restored := by
  unfold inductive.Nested.restore_all at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa only [List.nil_append] using restore_all_loop_refines _ before _ out after xs [] bodyRestoration model hw
    (by simpa using inputs) (by simp [alloc.vec.Vec.with_capacity]) h

end Kernel.Proof.Inductive
