import Metalean.Checker.Value.PartialHead

/-!
# The Ordinary-Before-Recursive Field Permutation

A constructor's fields in source order are split by whether their positivity shape is recursive. The canonical
permutation lists the ordinary positions in order, then the recursive ones in order: canonical slot `o` sits at
source position `toLean o`, and the first slots are exactly the ordinary positions.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value

namespace Layered.Check

/-- The source positions `0 … k-1`, the non-recursive ones first, each class in order. -/
def partitionOrder (k : Nat) (rec : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun j => !rec j) ++ (List.finRange k).filter rec

theorem partitionOrder_length (k : Nat) (rec : Fin k → Bool) : (partitionOrder k rec).length = k := by
  have h := List.length_eq_length_filter_add (l := List.finRange k) rec
  simp only [partitionOrder, List.length_append, List.length_finRange] at h ⊢
  omega

theorem mem_partitionOrder (k : Nat) (rec : Fin k → Bool) (j : Fin k) : j ∈ partitionOrder k rec := by
  cases h : rec j <;> simp [partitionOrder, h]

theorem partitionOrder_nodup (k : Nat) (rec : Fin k → Bool) : (partitionOrder k rec).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange k).filter _, (List.nodup_finRange k).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter] at ha hb
  simp [hb.2] at ha







end Layered.Check
