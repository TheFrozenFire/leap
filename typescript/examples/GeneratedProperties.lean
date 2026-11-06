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

private theorem accumulators_remaining (xs left right : Array JS.Number) (i count : Nat)
    (total : JS.Number) :
    let p := accumulatorsLoop xs left right i count total
    p.1.size = left.size + (xs.size - i) ∧
      p.2.1.size = right.size + (xs.size - i) ∧
      p.2.2.2.1 = count + (xs.size - i) := by
  fun_induction accumulatorsLoop xs left right i count total <;> simp_all +zetaDelta <;> omega

/-- Each input contributes to both copies and to the independent counter. -/
theorem accumulators_three (xs : Array JS.Number) :
    accumulators xs = JS.Number.ofNat (3 * xs.size) := by
  obtain ⟨hl, hr, hc⟩ := accumulators_remaining xs #[] #[] 0 0 (.ofNat 0)
  unfold accumulators
  dsimp only
  generalize hp : accumulatorsLoop xs #[] #[] 0 0 (.ofNat 0) = p at hl hr hc ⊢
  rcases p with ⟨left, right, i, count, total⟩
  simp only [Array.size_empty, Nat.sub_zero, Nat.zero_add] at hl hr hc
  dsimp only at hl hr hc ⊢
  rw [hl, hr, hc]
  congr 1
  omega

/-- Copying strings preserves their UTF-16 contents and order. -/
theorem stringCopy_eq (xs : Array JS.JSString) : stringCopy xs = xs := by
  simp [stringCopy]

/-- A formatted label includes the two literal code units separating its substitutions. -/
theorem label_length (name : JS.JSString) (count : JS.Number) :
    (label name count).length = name.length + 2 + count.toJSString.length := by
  simp only [label, JS.JSString.length_append]
  simp [JS.JSString.length]

/-- Swapping the two fields twice preserves the entire record. -/
theorem swapped_involutive (point : Point) : swapped (swapped point) = point := by
  cases point
  rfl

/-- The explicit argument-array effect appends one value in order. -/
theorem appendInPlace_toList (xs : Array JS.Number) (value : JS.Number) :
    (appendInPlace xs value).toList = xs.toList ++ [value] := by
  simp [appendInPlace]

/-- The mutually recursive predicates give complementary answers on every dense input. -/
theorem length_complement (xs : Array JS.Number) : evenLength xs = !oddLength xs := by
  generalize hn : xs.size = n
  induction n using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    conv => lhs; rw [evenLength]
    conv => rhs; rw [oddLength]
    by_cases h : xs.size = 0
    · simp only [h, ↓reduceDIte, Bool.not_false]
    · simp only [h, ↓reduceDIte]
      have ht : (xs.extract 1 xs.size).size < n := by simp [Array.size_extract]; omega
      have hi := ih _ ht (xs.extract 1 xs.size) rfl
      cases he : evenLength (xs.extract 1 xs.size) <;>
        cases ho : oddLength (xs.extract 1 xs.size) <;> simp_all only [Bool.not_false, Bool.not_true]

end Generated
