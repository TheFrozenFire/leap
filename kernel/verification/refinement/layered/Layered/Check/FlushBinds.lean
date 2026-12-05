import LeapRefinement.Fixpoint
import Kernel.Funs

namespace Layered.Check
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

/-- A returning flush submitted the pending jobs and finished the resulting input. -/
theorem flush_success_binds {inp inp' : parse.Input}
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧ ∃ sb, parse.STORE_BYTES = Result.ok sb ∧
      ∃ mid, parse.Input.submit inp sb = Result.ok (.Ok (), mid) ∧
        parse.Input.finish mid = Result.ok (.Ok (), inp') := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with | false => rfl | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, self2⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, hand2, h⟩ := bind_eq_ok h
    have hResOk : res = .Ok () ∧ self2 = inp' := by
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      cases hrc : res with
      | Err e =>
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hrc] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨rfl, (Prod.mk.inj (Result.ok_injective h)).2⟩
    obtain ⟨rfl, rfl⟩ := hResOk
    have hr2Ok : r2 = .Ok () := by
      unfold core.result.Result.and_then at hand2
      cases r2 with
      | Ok u => cases u; rfl
      | Err _ => simp [bind_ok] at hand2
    subst hr2Ok
    have hr1Fin : r1 = .Ok () ∧ parse.Input.finish self1 = Result.ok (.Ok (), self2) := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
      cases r1 with
      | Err _ =>
        simp [bind_ok] at hand1
      | Ok u =>
        cases u
        obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
        obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
        have hinjC := Result.ok_injective hcall
        simp only [Prod.mk.injEq] at hinjC
        obtain ⟨rfl, rfl, rfl⟩ := hinjC
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcal2
        obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
        have hinj5 := Prod.mk.inj (Result.ok_injective hcal2)
        obtain ⟨rfl, rfl⟩ := hinj5
        simp at hand1
        rw [hand1.1, hand1.2] at hfin5
        exact ⟨rfl, hfin5⟩
    obtain ⟨rfl, hfin2⟩ := hr1Fin
    exact ⟨htfFalse, sb, hsb, self1, hsub, hfin2⟩

end Layered.Check
