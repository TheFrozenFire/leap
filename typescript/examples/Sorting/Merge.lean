import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Merge sort

`verify_ts` generates the models of `mergeSort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags, including the loop invariant of `merge`. The residual obligations, which the automation leaves open, are proved here by their generated names: the invariant on entry (it needs `isSorted` of the empty array), its preservation, `merge`'s sortedness, `merge`'s capacity at its call in `mergeSort`, and `mergeSort`'s permutation and sortedness.
-/

namespace Sorting.Merge

open JS.Number

verify_ts "../sorting/mergeSort.ts"

theorem isSortedFrom_eq (x : JS.Number) (xs : Array JS.Number) : isSortedFrom x xs = if h : xs.size = 0 then some true else
    if JS.Number.lessThan xs[0] x = some false then isSortedFrom xs[0] (xs.extract 1 xs.size) else some false := by
  rw [isSortedFrom]; simp only [ts_model, isSortedFrom.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_eq (xs : Array JS.Number) : isSorted xs = if h : xs.size = 0 then some true else isSortedFrom xs[0] (xs.extract 1 xs.size) := by
  rw [isSorted]; simp only [ts_model, isSorted.body]; ts_exec []
  all_goals ts_auto [] []

theorem isSorted_sorted (xs : Array JS.Number) : isSorted xs = some true ↔ Sorted xs :=
  isSorted_some_iff isSortedFrom_eq isSorted_eq xs

theorem merge.loop_1.init := by
  intro s hs
  simp only [merge.loop_1.entry, merge.loop_1.frame, merge.loop_1.invariant] at *; simp only [ts_model] at *
  ts_exec []
  exact ⟨⟨hok_0, hok_1, by decide⟩, List.Perm.refl _, fun _ _ _ _ =>
    ⟨(isSorted_sorted _).mpr (sorted_of_size_le_one (by simp)), fun a ha => absurd ha (Nat.not_lt_zero _)⟩⟩

-- The symbolic run of the loop body takes more than the default heartbeat budget.
set_option maxHeartbeats 1000000 in
theorem merge.loop_1.preserved := by
  simp only [JS.Shallow.SM.LoopStep, merge.loop_1.cond, merge.loop_1.body, merge.loop_1.measure, merge.loop_1.frame, merge.loop_1.invariant] at *
  ts_exec []
  · rename_i hp hs _ _ _ _ hi0 _ hj0 hi hj hle _
    have hi' : s.i.toNat < s.left.size := by omega
    have hj' : s.j.toNat < s.right.size := by omega
    have e : (s.i + 1).toNat = s.i.toNat + 1 := by omega
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, fun nl nr sl sr => ?_⟩, by omega⟩
    · rw [e]
      refine (List.Perm.of_eq ?_).trans hp
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.left.toList) (i := s.i.toNat) (by simpa using hi')]
      simp
    · obtain ⟨hsorted, hbound⟩ := hs nl nr sl sr
      rw [isSorted_sorted] at hsorted sl sr ⊢
      rw [bounds_bang_iff hi0 hj0] at hbound
      obtain ⟨h1, h2⟩ := invariant_left sl sr ⟨hi', hj'⟩ hle ⟨hsorted, hbound⟩
      rw [← e, ← bounds_bang_iff (by omega) hj0] at h2
      exact ⟨h1, by simpa using h2⟩
  · have := ‹List.Perm (s.result ++ _ ++ _).toList _›.length_eq
    simp at this
    omega
  · rename_i hp hs _ _ _ _ hi0 _ hj0 hi hj hgt _
    have hi' : s.i.toNat < s.left.size := by omega
    have hj' : s.j.toNat < s.right.size := by omega
    have e : (s.j + 1).toNat = s.j.toNat + 1 := by omega
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, fun nl nr sl sr => ?_⟩, by omega⟩
    · rw [e]
      refine List.Perm.trans ?_ hp
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.right.toList) (i := s.j.toNat) (by simpa using hj')]
      simpa using List.Perm.append_left s.result.toList List.perm_middle.symm
    · obtain ⟨hsorted, hbound⟩ := hs nl nr sl sr
      rw [isSorted_sorted] at hsorted sl sr ⊢
      rw [bounds_bang_iff hi0 hj0] at hbound
      have hge : le s.right[s.j.toNat] s.left[s.i.toNat] :=
        (le_total (by simpa [getElem!_pos s.left s.i.toNat hi'] using nl _ hi') (by simpa [getElem!_pos s.right s.j.toNat hj'] using nr _ hj')).resolve_left hgt
      obtain ⟨h1, h2⟩ := invariant_right sl sr ⟨hi', hj'⟩ hge ⟨hsorted, hbound⟩
      rw [← e, ← bounds_bang_iff hi0 (by omega)] at h2
      exact ⟨h1, by simpa using h2⟩
  · have := ‹List.Perm (s.result ++ _ ++ _).toList _›.length_eq
    simp at this
    omega

theorem merge.ensures_2 := by
  intro r hr hc
  unfold merge at hr
  simp only [ts_model, merge.body] at *
  ts_loop «merge».loop_1.measure (fun s h => «merge».loop_1.exit «left» «right» «hok_0» «hok_1» «requires_1» s s («merge».loop_1.init «left» «right» «hok_0» «hok_1» «requires_1» s h)) [«merge».loop_1.entry, «merge».loop_1.frame, «merge».loop_1.invariant, «merge».loop_1.cond, «merge».loop_1.no_break, «merge».loop_1.no_return, ts_model, «merge».body]
  ts_exec []
  all_goals
    rename_i _ s _ hs sl nl sr nr _ _ _ _ hi0 _ hj0 _ _ _
    obtain ⟨hsorted, hbound⟩ := hs nl nr sl sr
    rw [isSorted_sorted] at hsorted sl sr ⊢
    rw [bounds_bang_iff hi0 hj0] at hbound
    have := invariant_finish sl sr ⟨hsorted, hbound⟩ (by omega)
    simpa [Array.append_assoc] using this

theorem mergeSort.merge_1.requires := by
  intro s hs
  simp only [mergeSort.at_5, ts_model] at *
  ts_exec [ih_mergeSort]
  rename_i _ _ _ hp₁ _ _ _ hp₂ _
  have h₁ := hp₁.length_eq
  have h₂ := hp₂.length_eq
  simp at h₁ h₂
  omega

theorem mergeSort.ensures_1 := by
  intro r hr
  unfold mergeSort at hr; simp only [ts_model, mergeSort.body] at *
  ts_exec [ih_mergeSort, merge_spec]
  · exact List.Perm.refl _
  · rename_i _ r₁ _ hp₁ _ r₂ _ hp₂ _ r _ hp _
    refine hp.trans ?_
    rw [Array.toList_append]
    refine (hp₁.append hp₂).trans (List.Perm.of_eq ?_)
    rw [← Array.toList_append, extract_partition]

theorem mergeSort.ensures_2 := by
  intro r hr hn
  unfold mergeSort at hr; simp only [ts_model, mergeSort.body] at *
  ts_exec [ih_mergeSort, merge_spec]
  · exact (isSorted_sorted _).mpr (sorted_of_size_le_one (by omega))
  · rename_i _ r₁ _ hp₁ hs₁ r₂ _ hp₂ hs₂ r _ _ hs
    replace hn := noNaN_bang_iff.mp hn
    have n₁ : NoNaN (xs.extract 0 (↑xs.size / 2 : Int).toNat) := fun b hb => hn b (mem_of_mem_extract hb)
    have n₂ : NoNaN (xs.extract (↑xs.size / 2 : Int).toNat xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact hs (noNaN_bang_iff.mpr (noNaN_of_perm hp₁ n₁)) (noNaN_bang_iff.mpr (noNaN_of_perm hp₂ n₂))
      (hs₁ (noNaN_bang_iff.mpr n₁)) (hs₂ (noNaN_bang_iff.mpr n₂))

/-! Without the NaN condition sortedness fails: `mergeSort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/

theorem mergeSort_with_nan : mergeSort #[ofNat 1, nan, ofNat 0] = some #[ofNat 0, nan, ofNat 1] := by
  decide +kernel

theorem mergeSort_with_nan_unsorted : ¬ Sorted #[ofNat 0, nan, ofNat 1] := by
  decide

end Sorting.Merge
