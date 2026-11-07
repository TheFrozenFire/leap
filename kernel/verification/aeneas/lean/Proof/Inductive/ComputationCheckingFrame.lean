import Proof.Inductive.CheckerCreation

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

end Kernel.Proof.Inductive
