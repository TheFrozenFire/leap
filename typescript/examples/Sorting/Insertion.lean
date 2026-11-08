import Sorting.Insert

open JS.Verify.Lib

/-!
# Insertion sort

`sort.ts` imports `insert` from `insert.ts`, which `Sorting.Insert` verifies, and `isSorted` for its contract. `verify_ts` generates the model of `sort`, which calls `insert`'s model, its link, which uses `insert`'s link theorem for the call of the imported binding, and the obligations of its contract, whose generated proofs use `insert_spec`. The residual obligations are proved here by their generated names: the permutation and sortedness of `sort`, and `insert`'s capacity at its call in `sort`, which follows from the permutation.
-/

namespace Sorting.Insertion

open JS.Number

verify_ts "../sorting/sort.ts"

theorem sort.insert_1.requires := by
  intro s hs x2 hx2 x3 hx3
  simp only [sort.at_3, ts_model] at *
  ts_exec [ih_sort]
  have hlt := ‹sort.measure _ < sort.measure _›
  rw [← hs] at hx3 hlt
  obtain ⟨r, hr, hp⟩ := ih_sort _ (by simp; omega) hlt
  simp only [hr, Option.some.injEq] at hx3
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
