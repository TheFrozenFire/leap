import JS.Verify
import JS.Verify.Lib

open JS.Verify.Lib

/-!
# Merge sort

`verify_ts` generates the models of `merge_sort.ts`, their links to the reference semantics, and the obligations of the contracts in its JSDoc tags: each function returns a permutation of its input, and a sorted array when no element is NaN (and, for `merge`, when the inputs are sorted). The strict comparison `left[i] < right[j]` takes from the right input on ties. The residual obligations, the invariant's preservation and the sortedness of both functions, are proved here by their generated names.
-/

namespace TheAlgorithms

open JS.Number

verify_ts "../thealgorithms/merge_sort.ts"
-- The symbolic run of the loop body takes more than the default heartbeat budget.
set_option maxHeartbeats 1000000 in
theorem merge.loop_1.preserved := by
  simp only [JS.Shallow.SM.LoopStep, merge.loop_1.cond, merge.loop_1.body, merge.loop_1.measure, merge.loop_1.frame, merge.loop_1.invariant] at *
  ts_exec []
  · rename_i hp hs _ _ _ _ hi0 _ hj0 hi hj hle _
    have hi' : s.leftIndex.toNat < s.left.size := by omega
    have hj' : s.rightIndex.toNat < s.right.size := by omega
    have e : (s.leftIndex + 1).toNat = s.leftIndex.toNat + 1 := by omega
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, fun nl nr sl sr => ?_⟩, by omega⟩
    · rw [e]
      refine (List.Perm.of_eq ?_).trans hp
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.left.toList) (i := s.leftIndex.toNat) (by simpa using hi')]
      simp
    · obtain ⟨hsorted, hbound⟩ := hs nl nr sl sr
      rw [sorted_bang_iff] at hsorted sl sr
      rw [bounds_bang_iff hi0 hj0] at hbound
      obtain ⟨h1, h2⟩ := invariant_left sl sr ⟨hi', hj'⟩ (le_of_lessThan hle) ⟨hsorted, hbound⟩
      rw [← e, ← bounds_bang_iff (by omega) hj0] at h2
      exact ⟨by simpa using sorted_bang_iff.mpr h1, by simpa using h2⟩
  · have := ‹List.Perm (s.result ++ _ ++ _).toList _›.length_eq
    simp at this
    omega
  · rename_i hp hs _ _ _ _ hi0 _ hj0 hi hj hgt _
    have hi' : s.leftIndex.toNat < s.left.size := by omega
    have hj' : s.rightIndex.toNat < s.right.size := by omega
    have e : (s.rightIndex + 1).toNat = s.rightIndex.toNat + 1 := by omega
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, fun nl nr sl sr => ?_⟩, by omega⟩
    · rw [e]
      refine List.Perm.trans ?_ hp
      simp only [Array.toList_append, Array.toList_push, toList_extract_size]
      rw [List.drop_eq_getElem_cons (l := s.right.toList) (i := s.rightIndex.toNat) (by simpa using hj')]
      simpa using List.Perm.append_left s.result.toList List.perm_middle.symm
    · obtain ⟨hsorted, hbound⟩ := hs nl nr sl sr
      rw [sorted_bang_iff] at hsorted sl sr
      rw [bounds_bang_iff hi0 hj0] at hbound
      have hge : le s.right[s.rightIndex.toNat] s.left[s.leftIndex.toNat] :=
        lessThan_false_of_not_true (by simpa [getElem!_pos s.left s.leftIndex.toNat hi'] using nl _ hi') (by simpa [getElem!_pos s.right s.rightIndex.toNat hj'] using nr _ hj') hgt
      obtain ⟨h1, h2⟩ := invariant_right sl sr ⟨hi', hj'⟩ hge ⟨hsorted, hbound⟩
      rw [← e, ← bounds_bang_iff hi0 (by omega)] at h2
      exact ⟨by simpa using sorted_bang_iff.mpr h1, by simpa using h2⟩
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
    rw [sorted_bang_iff] at hsorted sl sr
    rw [bounds_bang_iff hi0 hj0] at hbound
    have := sorted_bang_iff.mpr (invariant_finish sl sr ⟨hsorted, hbound⟩ (by omega))
    simpa [Array.append_assoc] using this

theorem mergeSort.ensures_2 := by
  intro r hr hn
  unfold mergeSort at hr; simp only [ts_model, mergeSort.body] at *
  ts_exec [ih_mergeSort, merge_spec]
  · exact sorted_bang_iff.mpr (sorted_of_size_le_one (by omega))
  · rename_i _ r₁ _ hp₁ hs₁ r₂ _ hp₂ hs₂ r _ _ hs
    replace hn := noNaN_bang_iff.mp hn
    have n₁ : NoNaN (array.extract 0 (↑array.size / 2 : Int).toNat) := fun b hb => hn b (mem_of_mem_extract hb)
    have n₂ : NoNaN (array.extract (↑array.size / 2 : Int).toNat array.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact hs (noNaN_bang_iff.mpr (noNaN_of_perm hp₁ n₁)) (noNaN_bang_iff.mpr (noNaN_of_perm hp₂ n₂))
      (hs₁ (noNaN_bang_iff.mpr n₁)) (hs₂ (noNaN_bang_iff.mpr n₂))

theorem mergeSort.merge_1.requires := by
  intro s hs x₁ h₁ x₂ h₂
  simp only [mergeSort.at_5, ts_model] at *
  ts_exec [ih_mergeSort]
  obtain ⟨r₁, e₁, p₁, -⟩ := ih_mergeSort _ (by simp; omega) ‹mergeSort.measure (array.extract 0 _) < _›
  obtain ⟨r₂, e₂, p₂, -⟩ := ih_mergeSort _ (by simp; omega) ‹mergeSort.measure (array.extract _ array.size) < _›
  rw [e₁, Option.some.injEq] at h₁
  rw [e₂, Option.some.injEq] at h₂
  subst h₁ h₂
  have l₁ := p₁.length_eq
  have l₂ := p₂.length_eq
  simp at l₁ l₂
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

end TheAlgorithms
