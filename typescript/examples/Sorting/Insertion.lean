import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Insertion sort

`verify_ts` generates the models of `sort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags. The residual obligations, which the automation leaves open, are proved here by their generated names: the inductive steps of the permutations and of sortedness, and `insert`'s capacity at its call in `sort`, which follows from the permutation.
-/

namespace Sorting.Insertion

open JS.Number

verify_ts "../sorting/sort.ts"

theorem isSortedFrom_eq (x : JS.Number) (xs : Array JS.Number) : isSortedFrom x xs = if h : xs.size = 0 then some true else
    if JS.Number.lessThan xs[0] x = some false then isSortedFrom xs[0] (xs.extract 1 xs.size) else some false := by
  rw [isSortedFrom]; simp only [ts_model, isSortedFrom.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_eq (xs : Array JS.Number) : isSorted xs = if h : xs.size = 0 then some true else isSortedFrom xs[0] (xs.extract 1 xs.size) := by
  rw [isSorted]; simp only [ts_model, isSorted.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = some true ↔ Sorted xs :=
  isSorted_some_iff isSortedFrom_eq isSorted_eq xs

theorem insert.returns := by
  unfold insert; simp only [ts_model, insert.body] at *
  ts_exec [ih_insert]
  all_goals first
    | (simp_all [ts_measure] <;> omega)
    | (have hl := ‹List.Perm _ _›.length_eq; simp at hl; omega)

theorem insert.ensures_1 := by
  intro r hr
  unfold insert at hr; simp only [ts_model, insert.body] at *
  ts_exec [ih_insert]
  all_goals first
    | (simp_all; done)
    | (rw [Array.toList_append, Array.toList_append, toList_head_tail (xs := xs) (by omega)]
       simp only [List.singleton_append, Array.toList_append] at *
       exact (List.Perm.cons _ ‹List.Perm _ _›).trans (List.Perm.swap _ _ _))

theorem insert.ensures_2 := by
  intro r hr ⟨⟨hx, hn⟩, hs⟩
  rw [isSorted_sorted] at hs ⊢
  replace hn := noNaN_bang_iff.mp hn
  replace hx : x.isNaN = false := by simpa using hx
  unfold insert at hr; simp only [ts_model, insert.body] at *
  ts_exec [ih_insert]
  · exact sorted_of_size_le_one (by simp)
  · have h0 : xs.size ≠ 0 := by omega
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    rw [Array.toList_append, toList_head_tail h0]
    simp only [List.singleton_append, List.pairwise_cons, List.mem_cons] at hs ⊢
    refine ⟨fun b hb => ?_, hs⟩
    rcases hb with rfl | hb
    · exact ‹_ = some false›
    · exact le_trans ‹_ = some false› (hs.1 b hb)
  · have h0 : xs.size ≠ 0 := by omega
    have hhead : xs[0].isNaN = false := hn _ (by simp)
    have htail : NoNaN (xs.extract 1 xs.size) := fun b hb => hn b (mem_tail h0 hb)
    have ih : (!x.isNaN) = true → _ := ‹(!x.isNaN) = true → _›
    replace ih := ih (by simpa using hx) (noNaN_bang_iff.mpr htail)
    have hp := ‹List.Perm _ (#[x] ++ xs.extract 1 xs.size).toList›
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    simp only [List.pairwise_cons] at hs
    rw [isSorted_sorted, isSorted_sorted] at ih
    have hle : le xs[0] x := (le_total hx hhead).resolve_left ‹¬_ = some false›
    rw [Array.toList_append]
    simp only [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih hs.2⟩
    have hb := hp.mem_iff.mp hb
    simp only [Array.toList_append, List.singleton_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hle
    · exact hs.1 b hb

theorem sort.insert_1.requires := by
  intro s hs x2 hx2 x3 hx3
  simp only [sort.at_3, ts_model] at *
  ts_exec [ih_sort]
  have hlt := ‹sort.measure _ < sort.measure _›
  rw [← hs] at hx3 hlt
  obtain ⟨r, hr, hp⟩ := ih_sort _ (by simp; omega) hlt
  simp only [hr, Option.map_some, Option.some.injEq] at hx3
  subst hx3
  have := hp.1.length_eq
  simp [sort.measure] at this hlt
  omega

theorem sort.ensures_1 := by
  intro r hr
  unfold sort at hr; simp only [ts_model, sort.body] at *
  ts_exec [ih_sort, insert_spec]
  · simp_all
  · have h0 : xs.size ≠ 0 := by omega
    rw [toList_head_tail h0]
    have hp := ‹List.Perm _ (#[xs[0]] ++ _).toList›
    simp only [Array.toList_append, List.singleton_append] at hp
    exact hp.trans (List.Perm.cons _ ‹List.Perm _ (xs.extract 1 xs.size).toList›)

theorem sort.ensures_2 := by
  intro r hr hn
  rw [isSorted_sorted]
  replace hn := noNaN_bang_iff.mp hn
  unfold sort at hr; simp only [ts_model, sort.body] at *
  ts_exec [ih_sort, insert_spec]
  · exact sorted_of_size_le_one (by simp)
  · rename_i h0 r₁ _ hp₁ hs₁ _ _ _ hs
    have h0 : xs.size ≠ 0 := by omega
    have htail : NoNaN (xs.extract 1 xs.size) := fun b hb => hn b (mem_tail h0 hb)
    rw [← isSorted_sorted]
    exact hs (by simpa using hn _ (by simp)) (noNaN_bang_iff.mpr (noNaN_of_perm hp₁ htail)) (hs₁ (noNaN_bang_iff.mpr htail))

/-! Without the NaN condition sortedness fails: `sort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/

theorem sort_with_nan : sort #[ofNat 1, nan, ofNat 0] = some #[ofNat 0, nan, ofNat 1] := by
  decide +kernel

theorem sort_with_nan_unsorted : ¬ Sorted #[ofNat 0, nan, ofNat 1] := by
  decide

end Sorting.Insertion
