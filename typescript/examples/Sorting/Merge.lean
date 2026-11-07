import JS.Verify
import Sorting.Order

/-!
# Merge sort

`verify_ts` generates the models of `mergeSort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags, including the loop invariant of `merge`. The residual obligations, which `ts_auto` leaves open, are proved here by their generated names.
-/

namespace Sorting.Merge

open JS.Number

verify_ts "../sorting/mergeSort.ts"

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = true ↔ Sorted xs :=
  isSorted_iff (fun x xs => isSortedFrom.eq_1 x xs) (fun xs => isSorted.eq_1 xs) xs

/-- The invariant's bound, `result[a] <= left[b]` for `i <= b` and `result[a] <= right[b]` for `j <= b`: no element of `result` is greater than what remains. -/
theorem bounds_iff {result left right : Array JS.Number} {i j : Nat} :
    (∀ a (ha : a < result.size), (∀ b (hb : i ≤ b ∧ b < left.size), lessThan left[b] result[a] = some false) ∧
      ∀ b (hb : j ≤ b ∧ b < right.size), lessThan right[b] result[a] = some false) ↔
    ∀ x ∈ result.toList, ∀ y ∈ left.toList.drop i ++ right.toList.drop j, le x y := by
  constructor
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hy
      simpa using (h a (by simpa using ha)).1 (i + k) ⟨by omega, by simp at hk; omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hy
      simpa using (h a (by simpa using ha)).2 (j + k) ⟨by omega, by simp at hk; omega⟩
  · intro h a ha
    have hx : result[a] ∈ result.toList := Array.mem_def.mp (Array.getElem_mem ha)
    refine ⟨fun b hb => h _ hx _ (List.mem_append_left _ ?_), fun b hb => h _ hx _ (List.mem_append_right _ ?_)⟩
    · exact List.mem_drop_iff_getElem.mpr ⟨b - i, by simp; omega, by simp [Nat.add_sub_cancel' hb.1]⟩
    · exact List.mem_drop_iff_getElem.mpr ⟨b - j, by simp; omega, by simp [Nat.add_sub_cancel' hb.1]⟩

theorem sorted_drop_head {xs : Array JS.Number} (hs : Sorted xs) {i : Nat} (h : i < xs.size) :
    ∀ b ∈ xs.toList.drop (i + 1), le xs[i] b := by
  have := hs.sublist (List.drop_sublist i _)
  rw [List.drop_eq_getElem_cons (by simpa using h), List.pairwise_cons] at this
  simpa using this.1

theorem mem_drop_succ {l : List α} {b : α} (hb : b ∈ l.drop (i + 1)) : b ∈ l.drop i := by
  rw [← List.tail_drop] at hb; exact List.mem_of_mem_tail hb

theorem mergeLoop.invariant_preserved_40 := by
  unfold mergeLoop.invariant at hinv ⊢
  obtain ⟨hp, hs⟩ := hinv
  split
  · rename_i h
    have hi : left[i] ∈ left.toList.drop i ++ right.toList.drop j := by
      simp [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
    have hj : right[j] ∈ left.toList.drop i ++ right.toList.drop j := by
      simp [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
    split
    · -- `left[i] <= right[j]`: `left[i]` moves to `result`.
      rename_i hle
      dsimp only
      refine ⟨(List.Perm.of_eq ?_).trans hp, fun hc => ?_⟩
      · simp only [Array.toList_append, Array.toList_push, toList_extract_size]
        rw [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
        simp
      obtain ⟨hsorted, hbound⟩ := hs hc
      obtain ⟨⟨⟨_, _⟩, hl⟩, hr⟩ := hc
      rw [isSorted_sorted] at hsorted hl hr ⊢
      rw [bounds_iff] at hbound ⊢
      refine ⟨?_, ?_⟩
      · unfold Sorted at hsorted ⊢
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hsorted, by simp, fun a ha b hb => by simp at hb; subst hb; exact hbound a ha _ hi⟩
      · intro a ha b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · rcases List.mem_append.mp hb with hb | hb
          · exact hbound a ha b (List.mem_append_left _ (mem_drop_succ hb))
          · exact hbound a ha b (List.mem_append_right _ hb)
        · rcases List.mem_append.mp hb with hb | hb
          · exact sorted_drop_head hl h.1 b hb
          · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
            rcases hb with rfl | hb
            · simpa using hle
            · exact le_trans (by simpa using hle) (sorted_drop_head hr h.2 b hb)
    · -- Otherwise `right[j] < left[i]`, and `right[j]` moves to `result`.
      rename_i hgt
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
      refine ⟨?_, ?_⟩
      · unfold Sorted at hsorted ⊢
        rw [Array.toList_push, List.pairwise_append]
        exact ⟨hsorted, by simp, fun a ha b hb => by simp at hb; subst hb; exact hbound a ha _ hj⟩
      · intro a ha b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · rcases List.mem_append.mp hb with hb | hb
          · exact hbound a ha b (List.mem_append_left _ hb)
          · exact hbound a ha b (List.mem_append_right _ (mem_drop_succ hb))
        · rcases List.mem_append.mp hb with hb | hb
          · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
            rcases hb with rfl | hb
            · simpa using hge
            · exact le_trans hge (sorted_drop_head hl h.1 b hb)
          · exact sorted_drop_head hr h.2 b hb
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
  simp only [Sorted, Array.toList_append, toList_extract_size, List.append_assoc] at hbound hs hl hr ⊢
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨hs, ⟨hl.sublist (List.drop_sublist _ _), hr.sublist (List.drop_sublist _ _), ?_⟩,
    fun a ha b hb => hbound a ha b hb⟩
  intro a ha b hb
  rcases Nat.lt_or_ge i left.size with h | h
  · have h' : right.size ≤ j := by omega
    simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h')] at hb
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at ha

theorem mergeSort.ensures_2 := by
  fun_induction mergeSort xs with
  | case1 => rfl
  | case2 xs _ mid left right ihl ihr =>
    refine (merge_spec _ _).1.trans ?_
    rw [Array.toList_append]
    refine (ihl.append ihr).trans (List.Perm.of_eq ?_)
    simp only [Array.toList_extract, List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := xs.toList.drop mid) (by simp), List.take_append_drop]

theorem mergeSort.ensures_3 := by
  intro hn
  replace hn := noNaN_iff.mp hn
  rw [isSorted_sorted]
  fun_induction mergeSort xs with
  | case1 xs h => exact sorted_of_size_le_one h
  | case2 xs _ mid left right ihl ihr =>
    have nl : NoNaN (xs.extract 0 mid) := fun b hb => hn b (mem_of_mem_extract hb)
    have nr : NoNaN (xs.extract mid xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    rw [← isSorted_sorted]
    refine (merge_spec _ _).2 ⟨⟨⟨noNaN_iff.mpr ?_, noNaN_iff.mpr ?_⟩, (isSorted_sorted _).mpr (ihl nl)⟩,
      (isSorted_sorted _).mpr (ihr nr)⟩
    · exact noNaN_of_perm (mergeSort.ensures_2 _) nl
    · exact noNaN_of_perm (mergeSort.ensures_2 _) nr

/-! Without the NaN condition sortedness fails: `mergeSort([1, NaN, 0])` is `[0, NaN, 1]`. -/

private theorem lessThan_zero_nan : lessThan (ofNat 0) nan = none := by decide

private theorem lessThan_nan_one : lessThan nan (ofNat 1) = none := by decide

private theorem lessThan_zero_one : lessThan (ofNat 0) (ofNat 1) = some true := by
  rw [ofNat, ofNat, lessThan_ofInt _ _ (by decide) (by decide)]
  rfl

theorem mergeSort_with_nan : mergeSort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [mergeSort, merge, mergeLoop, lessThan_zero_nan, lessThan_nan_one, lessThan_zero_one]

theorem mergeSort_with_nan_unsorted : ¬ Sorted (mergeSort #[ofNat 1, nan, ofNat 0]) := by
  rw [mergeSort_with_nan]
  decide

end Sorting.Merge
