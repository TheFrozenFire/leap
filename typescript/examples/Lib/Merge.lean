import Sorting.Proofs

namespace TheAlgorithms.Lib

open Sorting

theorem invariant_left {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (h : i < left.size ∧ j < right.size)
    (hle : le left[i] right[j]) (inv : Invariant left right result i j) :
    Invariant left right (result.push left[i]) (i + 1) j := by
  obtain ⟨hs, hrest⟩ := inv
  have hi : left[i] ∈ left.toList.drop i ++ right.toList.drop j := by
    simp [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
  refine ⟨?_, ?_⟩
  · rw [Array.toList_push, List.pairwise_append]
    exact ⟨hs, by simp, fun a ha b hb => by simp at hb; subst hb; exact hrest a ha _ hi⟩
  · intro a ha b hb
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rcases List.mem_append.mp hb with hb | hb
      · exact hrest a ha b (List.mem_append_left _ (mem_drop_succ hb))
      · exact hrest a ha b (List.mem_append_right _ hb)
    · rcases List.mem_append.mp hb with hb | hb
      · exact sorted_drop_head hl h.1 b hb
      · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
        rcases hb with rfl | hb
        · simpa using hle
        · exact le_trans (by simpa using hle) (sorted_drop_head hr h.2 b hb)

theorem invariant_right {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (h : i < left.size ∧ j < right.size)
    (hge : le right[j] left[i]) (inv : Invariant left right result i j) :
    Invariant left right (result.push right[j]) i (j + 1) := by
  obtain ⟨hs, hrest⟩ := inv
  have hj : right[j] ∈ left.toList.drop i ++ right.toList.drop j := by
    simp [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
  refine ⟨?_, ?_⟩
  · rw [Array.toList_push, List.pairwise_append]
    exact ⟨hs, by simp, fun a ha b hb => by simp at hb; subst hb; exact hrest a ha _ hj⟩
  · intro a ha b hb
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rcases List.mem_append.mp hb with hb | hb
      · exact hrest a ha b (List.mem_append_left _ hb)
      · exact hrest a ha b (List.mem_append_right _ (mem_drop_succ hb))
    · rcases List.mem_append.mp hb with hb | hb
      · rw [List.drop_eq_getElem_cons (by simp; omega), List.mem_cons] at hb
        rcases hb with rfl | hb
        · simpa using hge
        · exact le_trans hge (sorted_drop_head hl h.1 b hb)
      · exact sorted_drop_head hr h.2 b hb

theorem invariant_finish {left right result : Array JS.Number} {i j : Nat}
    (hl : Sorted left) (hr : Sorted right) (inv : Invariant left right result i j)
    (hend : left.size ≤ i ∨ right.size ≤ j) :
    Sorted (result ++ left.extract i left.size ++ right.extract j right.size) := by
  obtain ⟨hs, hrest⟩ := inv
  simp only [Sorted, Array.toList_append, toList_extract_size, List.append_assoc] at hrest ⊢
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨hs, ⟨hl.sublist (List.drop_sublist _ _), hr.sublist (List.drop_sublist _ _), ?_⟩,
    fun a ha b hb => hrest a ha b hb⟩
  intro a ha b hb
  rcases hend with h | h
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at ha
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at hb

end TheAlgorithms.Lib
