import TheAlgorithms.Models
import Lib.NumberOrder
import Lib.Merge

namespace TheAlgorithms

open Sorting JS.Number

/-- The merge loop preserves every element, including NaNs and signed zeros. -/
theorem mergeLoop_perm (left right result : Array JS.Number) (i j : Nat) :
    let p := mergeLoop left right result i j
    (p.1.toList ++ left.toList.drop p.2.1 ++ right.toList.drop p.2.2).Perm
      (result.toList ++ left.toList.drop i ++ right.toList.drop j) := by
  fun_induction mergeLoop left right result i j with
  | case1 result i j h _ result' i' ih =>
    refine ih.trans (List.Perm.of_eq ?_)
    rw [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
    simp [result', i']
  | case2 result i j h _ result' j' ih =>
    refine ih.trans ?_
    rw [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
    simpa [result', j'] using List.Perm.append_left result.toList List.perm_middle.symm
  | case3 => simp

/-- The strict comparison chooses the right input on ties. -/
theorem mergeLoop_invariant {left right : Array JS.Number} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) (result : Array JS.Number) (i j : Nat)
    (inv : Invariant left right result i j) :
    let p := mergeLoop left right result i j
    Invariant left right p.1 p.2.1 p.2.2 ∧ (left.size ≤ p.2.1 ∨ right.size ≤ p.2.2) := by
  fun_induction mergeLoop left right result i j with
  | case1 result i j h hlt _ _ ih =>
    exact ih (Lib.invariant_left hl hr h (le_of_lessThan hlt) inv)
  | case2 result i j h hnlt _ _ ih =>
    have hge : le right[j] left[i] :=
      lessThan_false_of_not_true (nl _ (by simp)) (nr _ (by simp)) hnlt
    exact ih (Lib.invariant_right hl hr h hge inv)
  | case3 result i j h => exact ⟨inv, by dsimp only; omega⟩

/-- Merging preserves the multiset of both input sequences without numeric preconditions. -/
theorem merge_perm (left right : Array JS.Number) :
    (merge left right).toList.Perm (left.toList ++ right.toList) := by
  have := mergeLoop_perm left right #[] 0 0
  simp only [merge]
  generalize mergeLoop left right #[] 0 0 = p at this ⊢
  rcases p with ⟨r, i, j⟩
  rw [Array.toList_append, Array.toList_append, toList_extract_size, toList_extract_size]
  simpa using this

/-- Merging sorted inputs without NaN produces a sorted sequence. -/
theorem merge_sorted {left right : Array JS.Number} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) : Sorted (merge left right) := by
  have hi := mergeLoop_invariant hl hr nl nr #[] 0 0 ⟨by simp, by simp⟩
  simp only [merge]
  generalize mergeLoop left right #[] 0 0 = p at hi ⊢
  exact Lib.invariant_finish hl hr hi.1 hi.2

/-- Sorting preserves the exact Number encodings and their multiplicities. -/
theorem mergeSort_perm (xs : Array JS.Number) : (mergeSort xs).toList.Perm xs.toList := by
  fun_induction mergeSort xs with
  | case1 xs h => exact List.Perm.of_eq (by simp)
  | case2 xs h mid left right ihl ihr =>
    refine (merge_perm _ _).trans ((ihl.append ihr).trans (List.Perm.of_eq ?_))
    dsimp only [left, right]
    simp only [Array.toList_extract, List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := xs.toList.drop mid) (by simp), List.take_append_drop]

/-- Sorting is correct for all binary64 values except NaN, including infinities and signed zero. -/
theorem mergeSort_sorted {xs : Array JS.Number} (hn : NoNaN xs) : Sorted (mergeSort xs) := by
  fun_induction mergeSort xs with
  | case1 xs h => simpa using sorted_of_size_le_one h
  | case2 xs h mid left right ihl ihr =>
    have nl : NoNaN (xs.extract 0 mid) := fun b hb => hn b (mem_of_mem_extract hb)
    have nr : NoNaN (xs.extract mid xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact merge_sorted (ihl nl) (ihr nr) (noNaN_of_perm (mergeSort_perm _) nl)
      (noNaN_of_perm (mergeSort_perm _) nr)

/-- The shallow model returns a sorted permutation whenever the input has no NaN. -/
theorem mergeSort_correct {xs : Array JS.Number} (hn : NoNaN xs) :
    Sorted (mergeSort xs) ∧ (mergeSort xs).toList.Perm xs.toList :=
  ⟨mergeSort_sorted hn, mergeSort_perm xs⟩

end TheAlgorithms
