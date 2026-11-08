import Proof.Nbe.ReductionLeading

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A spine without projections is the application spine of one argument list. -/
theorem noProj_appElims {es : List CElim} (h : NoProj es) : ∃ args, es = appElims args := by
  induction es with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
    obtain ⟨a, rfl⟩ := h e (by simp)
    obtain ⟨args, he⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨a :: args, by simp [appElims, he]⟩

/-- Three arguments form a fixed three-element list. -/
theorem args_length_three {args : List CVal} (h : args.length = 3) :
    ∃ a b c, args = [a, b, c] := by
  cases args with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b ys =>
      cases ys with
      | nil => simp at h
      | cons c zs =>
        have hz : zs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
        exact ⟨a, b, c, by rw [hz]⟩

/-- The first stored universe is the first reading, or both level lists are empty. -/
theorem levels_first_spec {R : Rd} {ls : Slice Std.U32} {us : List Lvl} {level}
    (hr : List.Forall₂ R.LvlReads ls.val us) (h : core.slice.Slice.first ls = ok level) :
    match level with
    | none => us = []
    | some i => ∃ u tail, us = u :: tail ∧ R.LvlReads i u := by
  unfold core.slice.Slice.first at h
  have he := Result.ok_injective h
  generalize hvs : ls.val = vs at hr he
  cases hr with
  | nil =>
    simp only [List.head?_nil] at he
    cases he
    rfl
  | cons hi ht =>
    simp only [List.head?_cons] at he
    cases he
    exact ⟨_, _, rfl, hi⟩

end Kernel.Proof.Nbe
