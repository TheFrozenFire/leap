import Sorting.Order

/-! Lemmas about sorted arrays and the merge loop's invariant in membership form, shared by `Sorting.Merge` and `Lib.Merge`. -/

namespace Sorting

/-- What a merge loop keeps true, for sorted inputs without NaN: `result` is sorted and no greater than anything that remains. -/
def Invariant (left right result : Array JS.Number) (i j : Nat) : Prop :=
  result.toList.Pairwise (fun a b => le a b) ∧
    ∀ a ∈ result.toList, ∀ b ∈ left.toList.drop i ++ right.toList.drop j, le a b

theorem sorted_drop_head {xs : Array JS.Number} (hs : Sorted xs) {i : Nat} (h : i < xs.size) :
    ∀ b ∈ xs.toList.drop (i + 1), le xs[i] b := by
  have := hs.sublist (List.drop_sublist i _)
  rw [List.drop_eq_getElem_cons (by simpa using h), List.pairwise_cons] at this
  simpa using this.1

theorem mem_drop_succ {l : List α} {b : α} (hb : b ∈ l.drop (i + 1)) : b ∈ l.drop i := by
  rw [← List.tail_drop] at hb; exact List.mem_of_mem_tail hb

end Sorting
