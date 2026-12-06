import Kernel
import LeapRefinement.Fixpoint

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

/-! The checkpoint and store returned by an accepted worker check. -/

namespace Layered.Check
/-- A successful checker returns the store at its original checkpoint or clears its term-dependent caches before rewinding. -/
theorem check_one_checkpoint {t t' ev s s' job base b b'}
    (run : parse.check_one t ev s job base b = ok ((t', s', .Ok ()), b')) :
    ∃ next keep, parse.check_job t ev s job = ok (next, keep, .Ok ()) ∧
      ((t' = next ∧ s' = keep ∧ term.Terms.checkpoint next = ok base) ∨
       (term.Terms.rewind next base = ok t' ∧ (nbe.Store.release_values keep = ok s' ∨ nbe.Store.clear keep = ok s'))) := by
  unfold parse.check_one at run
  obtain ⟨⟨next, keep, verdict⟩, jobRun, run⟩ := bind_eq_ok run
  obtain ⟨size, _, run⟩ := bind_eq_ok run
  simp only [lift, bind_ok] at run
  cases verdict with
  | Err err =>
    iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok u =>
    cases u
    refine ⟨next, keep, jobRun, ?_⟩
    obtain ⟨choice, selected, run⟩ := bind_eq_ok run
    have trimmed (reset : choice = .inl ()) : term.Terms.rewind next base = ok t' ∧
        (nbe.Store.release_values keep = ok s' ∨ nbe.Store.clear keep = ok s') := by
      rw [reset] at run
      dsimp only at run
      split at run
      · obtain ⟨_, release, run⟩ := bind_eq_ok run
        obtain ⟨_, rewind, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨rewind, Or.inl release⟩
      · obtain ⟨_, clear_, run⟩ := bind_eq_ok run
        obtain ⟨_, rewind, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨rewind, Or.inr clear_⟩
    split at selected
    · exact .inr (trimmed (Result.ok_injective selected).symm)
    · obtain ⟨actual, checkpoint, selected⟩ := bind_eq_ok selected
      obtain ⟨ne, cmp, selected⟩ := bind_eq_ok selected
      cases ne with
      | true => exact .inr (trimmed (Result.ok_injective selected).symm)
      | false =>
        cases Result.ok_injective selected
        cases Result.ok_injective run
        have eq : actual = base := by
          obtain ⟨m,n⟩ := actual
          obtain ⟨i,j⟩ := base
          simp [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqUsize.ne, liftFun2] at cmp
          by_cases h : m.val = i.val
          · exact Prod.ext (UScalar.eq_of_val_eq h) (UScalar.eq_of_val_eq (by simpa [h] using cmp))
          · simp [h] at cmp
        exact .inl ⟨rfl, rfl, eq ▸ checkpoint⟩

end Layered.Check
