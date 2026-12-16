import Layered.Check.Uniform

/-!
# Structural Equality of Supplied Recursors (`inductive.rs:120-145`)

`verify_recs` compares a supplied recursor's type and rule right-hand sides with the generated ones by
`same_term`, a structural walk that compares compound nodes child by child, leaves by `Node::eq`, and
remembers the pairs it has accepted. An accepted comparison means the two handles read to the same
raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

theorem allM_eq_true {f : U32 × U32 → Result Bool} (hf : ∀ p, f p = Result.ok (decide (p.1 = p.2))) :
    ∀ (xs ys : List U32), List.allM f (xs.zip ys) = Result.ok true → xs.length = ys.length → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ hl
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys hall hl
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons, hf, bind_tc_ok] at hall
      by_cases hxy : x = y
      · subst hxy
        simp only [decide_true, ↓reduceIte] at hall
        rw [ih ys hall (by simpa using hl)]
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hall
        exact absurd (Result.ok_injective hall) (by decide)

theorem vec_u32_eq_true {v1 v2 : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v1 v2 = Result.ok true) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq at h
  split at h
  · rename_i hlen
    exact allM_eq_true (fun _ => rfl) _ _ h hlen
  · simp at h


end Layered.Check
