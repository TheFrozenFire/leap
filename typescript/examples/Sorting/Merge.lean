import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Merge sort

`verify_ts` generates the models of `mergeSort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags, including the loop invariant of `merge`. The residual obligations, which `ts_auto` leaves open, are proved here by their generated names.
-/

namespace Sorting.Merge

open JS.Number

verify_ts "../sorting/mergeSort.ts"

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = true ↔ Sorted xs :=
  isSorted_iff (fun x xs => isSortedFrom.eq_1 x xs) (fun xs => isSorted.eq_1 xs) xs

theorem mergeLoop.invariant_preserved_40 := by
  unfold mergeLoop.invariant at hinv ⊢
  obtain ⟨hp, hs⟩ := hinv
  split
  · rename_i h
    split
    · rename_i hle
      dsimp only
      refine ⟨(List.Perm.of_eq ?_).trans hp, fun hc => ?_⟩
      · simp only [Array.toList_append, Array.toList_push, toList_extract_size]
        rw [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
        simp
      obtain ⟨hsorted, hbound⟩ := hs hc
      obtain ⟨⟨⟨_, _⟩, hl⟩, hr⟩ := hc
      rw [isSorted_sorted] at hsorted hl hr ⊢
      rw [bounds_iff] at hbound ⊢
      exact invariant_left hl hr h hle ⟨hsorted, hbound⟩
    · rename_i hgt
      dsimp only
      refine ⟨List.Perm.trans ?_ hp, fun hc => ?_⟩
      · simp only [Array.toList_append, Array.toList_push, toList_extract_size]
        rw [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
        simpa using List.Perm.append_left result.toList List.perm_middle.symm
      obtain ⟨hsorted, hbound⟩ := hs hc
      obtain ⟨⟨⟨nl, nr⟩, hl⟩, hr⟩ := hc
      rw [isSorted_sorted] at hsorted hl hr ⊢
      rw [bounds_iff] at hbound ⊢
      have hge : le right[j] left[i] :=
        (le_total (by simpa using nl i h.1) (by simpa using nr j h.2)).resolve_left (by simpa using hgt)
      exact invariant_right hl hr h hge ⟨hsorted, hbound⟩
  · trivial

theorem merge.ensures_30 := by
  intro hc
  have hloop := mergeLoop_entry left right
  unfold merge
  ts_loop_result mergeLoop (result i j)
  obtain ⟨⟨_, hinv⟩, hend⟩ := hloop
  obtain ⟨hs, hbound⟩ := hinv hc
  obtain ⟨⟨_, hl⟩, hr⟩ := hc
  rw [isSorted_sorted] at hs hl hr ⊢
  rw [bounds_iff] at hbound
  exact invariant_finish hl hr ⟨hs, hbound⟩ (by omega)

theorem mergeSort.ensures_2 := by
  fun_induction mergeSort xs with
  | case1 => rfl
  | case2 xs _ mid left right ihl ihr =>
    refine (merge_spec _ _).1.trans ?_
    rw [Array.toList_append]
    refine (ihl.append ihr).trans (List.Perm.of_eq ?_)
    simpa only [Array.toList_append] using congrArg Array.toList (extract_partition xs mid)

theorem mergeSort.ensures_3 := by
  intro hn
  replace hn := noNaN_iff.mp hn
  rw [isSorted_sorted]
  fun_induction mergeSort xs with
  | case1 xs h => exact sorted_of_size_le_one h
  | case2 xs _ mid left right ihl ihr =>
    have nl : NoNaN (xs.extract 0 mid) := noNaN_extract hn _ _
    have nr : NoNaN (xs.extract mid xs.size) := noNaN_extract hn _ _
    rw [← isSorted_sorted]
    refine (merge_spec _ _).2 ⟨⟨⟨noNaN_iff.mpr ?_, noNaN_iff.mpr ?_⟩, (isSorted_sorted _).mpr (ihl nl)⟩,
      (isSorted_sorted _).mpr (ihr nr)⟩
    · exact noNaN_of_perm (mergeSort.ensures_2 _) nl
    · exact noNaN_of_perm (mergeSort.ensures_2 _) nr

/-! Without the NaN condition sortedness fails: `mergeSort([1, NaN, 0])` is `[0, NaN, 1]`. -/

theorem mergeSort_with_nan : mergeSort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [mergeSort, merge, mergeLoop, lessThan_ofNat]

theorem mergeSort_with_nan_unsorted : ¬ Sorted (mergeSort #[ofNat 1, nan, ofNat 0]) := by
  rw [mergeSort_with_nan]
  decide

end Sorting.Merge
