import Generated

namespace Generated

private theorem head_tail {xs : Array α} (h : xs.size ≠ 0) :
    xs.toList = xs[0] :: (xs.extract 1 xs.size).toList := by
  rcases xs with ⟨_ | ⟨a, l⟩⟩
  · simp at h
  · simp

/-- The recursive copy preserves every element, including NaN and signed zero. -/
theorem copy_eq (xs : Array JS.Number) : copy xs = xs := by
  apply Array.toList_inj.mp
  fun_induction copy xs with
  | case1 xs h => simp_all
  | case2 xs h0 head tail ih =>
    rw [Array.toList_append, ih]
    exact (head_tail h0).symm

/-- The recursive reverse reverses the order of the elements. -/
theorem reverse_toList (xs : Array JS.Number) : (reverse xs).toList = xs.toList.reverse := by
  fun_induction reverse xs with
  | case1 xs h => simp_all
  | case2 xs h0 head tail ih =>
    rw [Array.toList_append, ih]
    conv => rhs; rw [head_tail h0, List.reverse_cons]

/-- Concatenation preserves the order of the two input sequences. -/
theorem append_toList (left right : Array JS.Number) :
    (append left right).toList = left.toList ++ right.toList := by
  simp [append]

end Generated
