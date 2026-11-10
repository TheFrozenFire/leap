import Proof.Inductive.CheckerCreation
import Proof.Inductive.OmittedRecursors

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Checking a recursor computation rule retains every parser field except terms and checking storage, for either Rust verdict. -/
theorem check_recursor_rules_frame {before after declaration result}
    (h : inductive.check_recursor_rules before declaration = ok (result, after)) :
    after = {before with t := after.t, checks := after.checks} := by
  unfold inductive.check_recursor_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, checker⟩, _, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  rfl

/-- Iterated computation-rule checking changes only terms and checking storage. -/
theorem check_computation_rules_loop_frame :
    ∀ iter before result after,
      inductive.check_computation_rules_loop iter before = ok (result, after) →
      after = {before with t := after.t, checks := after.checks} := by
  partial_induct inductive.check_computation_rules_loop
  intro rec ih iter before result after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    rfl
  | some declaration =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨verdict, middle⟩, checked, h⟩ := bind_eq_ok h
    have frame := check_recursor_rules_frame checked
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases verdict with
    | Err error =>
      cases Result.ok_injective h
      exact frame
    | Ok unit =>
      have tail := ih _ _ _ _ h
      rw [frame] at tail
      exact tail

/-- Public computation-rule checking retains the environment and all parser state outside its syntax and checker storage. -/
theorem check_computation_rules_frame {before after declarations result}
    (h : inductive.check_computation_rules before declarations = ok (result, after)) :
    after = {before with t := after.t, checks := after.checks} := by
  unfold inductive.check_computation_rules at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact check_computation_rules_loop_frame _ _ _ _ h

/-- Successful subject-reduction checking accepts only recursor declarations. -/
theorem check_recursor_rules_kind {before after declaration}
    (call : inductive.check_recursor_rules before declaration = ok (.Ok (), after)) :
    ∃ np ni nm minors rules k parent, declaration.kind = .Recursor np ni nm minors rules k parent := by
  unfold inductive.check_recursor_rules at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, checker⟩, checked, call⟩ := bind_eq_ok call
  unfold inductive.recursor_rules_preserve_types at checked
  cases kind : declaration.kind <;> simp only [kind] at checked <;> try {simp at checked}
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- Every declaration traversed by the successful computation-rule checker is a recursor. -/
theorem check_computation_rules_loop_kinds : ∀ iter before after,
    inductive.check_computation_rules_loop iter before = ok (.Ok (), after) →
    RecursorDeclarations (iter.slice.val.drop iter.i) := by
  partial_induct inductive.check_computation_rules_loop
  intro rec ih iter before after call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining env.Decl _ _ _ step
  cases item with
  | none => simpa only [remaining] using (show RecursorDeclarations [] from by intro d h; cases h)
  | some declaration =>
    try dsimp only at call
    obtain ⟨⟨result, middle⟩, checked, call⟩ := bind_eq_ok call
    cases result with
    | Err error => simp at call
    | Ok unit =>
      have tail := ih _ _ _ call
      dsimp only at remaining
      rw [remaining]
      intro d member
      rcases List.mem_cons.mp member with rfl | member
      · exact check_recursor_rules_kind checked
      · exact tail d member

/-- Computation-rule checking certifies the kinds of all proposed declarations before activation. -/
theorem check_computation_rules_kinds {before after declarations}
    (call : inductive.check_computation_rules before declarations = ok (.Ok (), after)) :
    RecursorDeclarations declarations.val := by
  unfold inductive.check_computation_rules at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_computation_rules_loop_kinds _ _ _ call

end Kernel.Proof.Inductive
