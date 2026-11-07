import JS.Verify
import Sorting.Order

/-!
# Insertion sort

`verify_ts` generates the models of `sort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags. The residual obligations, which `ts_auto` leaves open, are proved here by their generated names.
-/

namespace Sorting.Insertion

open JS.Number

verify_ts "../sorting/sort.ts"

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = true ↔ Sorted xs :=
  isSorted_iff (fun x xs => isSortedFrom.eq_1 x xs) (fun xs => isSorted.eq_1 xs) xs

theorem insert.ensures_17 := by
  simp only [Array.toList_append, List.singleton_append]
  fun_induction insert x xs with
  | case1 xs h => simp_all
  | case2 => simp
  | case3 xs h0 head tail _ ih =>
    simp only [Array.toList_append, List.singleton_append] at ih ⊢
    rw [toList_head_tail h0]
    exact (List.Perm.cons head ih).trans (List.Perm.swap x head tail.toList)

theorem insert.ensures_18 := by
  rintro ⟨⟨hx, hn⟩, hs⟩
  rw [isSorted_sorted] at hs ⊢
  replace hn := noNaN_iff.mp hn
  replace hx : x.isNaN = false := by simpa using hx
  fun_induction insert x xs with
  | case1 => simp [Sorted]
  | case2 xs h0 head h =>
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    rw [Array.toList_append, toList_head_tail h0]
    simp only [List.singleton_append, List.pairwise_cons, List.mem_cons] at hs ⊢
    refine ⟨fun b hb => ?_, hs⟩
    rcases hb with rfl | hb
    · exact h
    · exact le_trans h (hs.1 b hb)
  | case3 xs h0 head tail h ih =>
    have hhead : head.isNaN = false := hn _ (by simp [head])
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    unfold Sorted at hs ih ⊢
    rw [toList_head_tail h0] at hs
    simp only [List.pairwise_cons] at hs
    have hle : le head x := (le_total hx hhead).resolve_left (by simpa using h)
    rw [Array.toList_append]
    simp only [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih hs.2 htail⟩
    have hb := (insert.ensures_17 x tail).mem_iff.mp hb
    simp only [Array.toList_append, List.singleton_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hle
    · exact hs.1 b hb

theorem sort.ensures_27 := by
  fun_induction sort xs with
  | case1 xs h => simp_all
  | case2 xs h0 head tail ih =>
    rw [toList_head_tail h0]
    refine (insert_spec head (sort tail)).1.trans ?_
    rw [Array.toList_append]
    exact List.Perm.cons head ih

theorem sort.ensures_28 := by
  intro hn
  replace hn := noNaN_iff.mp hn
  rw [isSorted_sorted]
  fun_induction sort xs with
  | case1 => simp [Sorted]
  | case2 xs h0 head tail ih =>
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    rw [← isSorted_sorted] at ih ⊢
    refine (insert_spec head (sort tail)).2 ⟨⟨by simpa using hn _ (by simp [head]), noNaN_iff.mpr ?_⟩, ih htail⟩
    exact noNaN_of_perm (sort.ensures_27 tail) htail

/-! Without the NaN condition sortedness fails: `sort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/

private theorem lessThan_zero_nan : lessThan (ofNat 0) nan = none := by decide

private theorem lessThan_nan_one : lessThan nan (ofNat 1) = none := by decide

private theorem lessThan_zero_one : lessThan (ofNat 0) (ofNat 1) = some true := by
  rw [ofNat, ofNat, lessThan_ofInt _ _ (by decide) (by decide)]
  rfl

theorem sort_with_nan : sort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [sort, insert, lessThan_zero_nan, lessThan_nan_one, lessThan_zero_one]

theorem sort_with_nan_unsorted : ¬ Sorted (sort #[ofNat 1, nan, ofNat 0]) := by
  rw [sort_with_nan]
  decide

end Sorting.Insertion
