import Sorting.Model
import Sorting.Order

namespace Sorting

open JS.Number

/-- What `const [head, ...tail] = xs` takes apart. -/
theorem toList_head_tail {xs : Array α} (h : xs.size ≠ 0) :
    xs.toList = xs[0] :: (xs.extract 1 xs.size).toList := by
  rcases xs with ⟨_ | ⟨a, l⟩⟩
  · simp at h
  · simp

theorem mem_tail {xs : Array α} (h : xs.size ≠ 0) {b : α} (hb : b ∈ xs.extract 1 xs.size) : b ∈ xs := by
  rw [Array.mem_def, toList_head_tail h]
  exact List.mem_cons_of_mem _ (Array.mem_def.mp hb)

/-- `xs.slice(i)`. -/
theorem toList_extract_size {xs : Array α} : (xs.extract i xs.size).toList = xs.toList.drop i := by
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem mem_of_mem_extract {xs : Array α} {b : α} (hb : b ∈ xs.extract i j) : b ∈ xs := by
  simp only [Array.mem_def, Array.toList_extract, List.extract_eq_take_drop] at hb ⊢
  exact List.mem_of_mem_drop (List.mem_of_mem_take hb)

/-- `insert` returns a rearrangement of its inputs. -/
theorem insert_perm (x : JS.Number) (xs : Array JS.Number) :
    (insert x xs).toList.Perm (x :: xs.toList) := by
  fun_induction insert x xs with
  | case1 xs h => simp_all
  | case2 xs h0 head h => simp
  | case3 xs h0 head tail h ih =>
    rw [Array.toList_append, toList_head_tail h0]
    exact (List.Perm.cons head ih).trans (List.Perm.swap x head tail.toList)

/-- `sort` returns a rearrangement of its input, NaN or not. -/
theorem sort_perm (xs : Array JS.Number) : (sort xs).toList.Perm xs.toList := by
  fun_induction sort xs with
  | case1 xs h => simp_all
  | case2 xs h0 head tail ih =>
    rw [toList_head_tail h0]
    exact (insert_perm _ _).trans (List.Perm.cons _ ih)

theorem insert_sorted {x : JS.Number} {xs : Array JS.Number} (hx : x.isNaN = false) (hn : NoNaN xs)
    (hs : Sorted xs) : Sorted (insert x xs) := by
  fun_induction insert x xs with
  | case1 xs h => simp [Sorted]
  | case2 xs h0 head h =>
    unfold Sorted at hs ⊢
    rw [toList_head_tail h0] at hs
    rw [Array.toList_append, toList_head_tail h0]
    simp only [List.singleton_append, List.pairwise_cons, List.mem_cons] at hs ⊢
    refine ⟨fun b hb => ?_, hs⟩
    rcases hb with rfl | hb
    · exact h
    · exact le_trans h (hs.1 b hb)
  | case3 xs h0 head tail h ih =>
    have hhead : head.isNaN = false := hn _ (by simp [head])
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    unfold Sorted at hs ih ⊢
    rw [toList_head_tail h0] at hs
    simp only [List.pairwise_cons] at hs
    have hle : le head x := (le_total hx hhead).resolve_left (by simpa using h)
    rw [Array.toList_append]
    simp only [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih htail hs.2⟩
    rcases List.mem_cons.mp ((insert_perm x tail).mem_iff.mp hb) with rfl | hb
    · exact hle
    · exact hs.1 b hb

/-- `sort` returns a sorted array, provided no element is NaN. -/
theorem sort_sorted {xs : Array JS.Number} (hn : NoNaN xs) : Sorted (sort xs) := by
  fun_induction sort xs with
  | case1 xs h => simp [Sorted]
  | case2 xs h0 head tail ih =>
    have htail : NoNaN tail := fun b hb => hn b (mem_tail h0 hb)
    refine insert_sorted (hn _ (by simp [head])) (fun b hb => ?_) (ih htail)
    exact htail b (Array.mem_def.mpr ((sort_perm tail).mem_iff.mp (Array.mem_def.mp hb)))

private theorem lessThan_zero_nan : lessThan (ofNat 0) nan = none := by decide

private theorem lessThan_nan_one : lessThan nan (ofNat 1) = none := by decide

private theorem lessThan_zero_one : lessThan (ofNat 0) (ofNat 1) = some true := by
  rw [ofNat, ofNat, lessThan_ofInt _ _ (by decide) (by decide)]
  rfl

/-- Without the NaN condition the theorem is false: `sort([1, NaN, 0])` is `[0, NaN, 1]`, and `0 <= NaN` is false. -/
theorem sort_with_nan : sort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [sort, insert, lessThan_zero_nan, lessThan_nan_one, lessThan_zero_one]

theorem sort_with_nan_unsorted : ¬ Sorted (sort #[ofNat 1, nan, ofNat 0]) := by
  rw [sort_with_nan]
  decide

/-- The loop moves elements from what remains of `left` and `right` to `result`. -/
theorem loop_perm (left right result : Array JS.Number) (i j : Nat) :
    let p := mergeLoop left right result i j
    (p.1.toList ++ left.toList.drop p.2.1 ++ right.toList.drop p.2.2).Perm
      (result.toList ++ left.toList.drop i ++ right.toList.drop j) := by
  fun_induction mergeLoop left right result i j with
  | case1 result i j h _ result' i' ih =>
    refine ih.trans (List.Perm.of_eq ?_)
    rw [List.drop_eq_getElem_cons (l := left.toList) (i := i) (by simp; omega)]
    simp [result', i']
  | case2 result i j h _ result' j' ih =>
    refine ih.trans ?_
    rw [List.drop_eq_getElem_cons (l := right.toList) (i := j) (by simp; omega)]
    simpa [result', j'] using List.Perm.append_left result.toList List.perm_middle.symm
  | case3 => simp

/-- What the loop keeps true, for sorted inputs without NaN: `result` is sorted and no greater than anything that remains. -/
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

theorem loop_invariant {left right : Array JS.Number} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) (result : Array JS.Number) (i j : Nat)
    (inv : Invariant left right result i j) :
    let p := mergeLoop left right result i j
    Invariant left right p.1 p.2.1 p.2.2 ∧ (left.size ≤ p.2.1 ∨ right.size ≤ p.2.2) := by
  fun_induction mergeLoop left right result i j with
  | case1 result i j h hle _ _ ih =>
    -- `left[i] <= right[j]`: `left[i]` moves to `result`.
    apply ih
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
  | case2 result i j h hgt _ _ ih =>
    -- Otherwise `right[j] < left[i]`, and `right[j]` moves to `result`.
    apply ih
    obtain ⟨hs, hrest⟩ := inv
    have hge : le right[j] left[i] :=
      (le_total (nl _ (by simp)) (nr _ (by simp))).resolve_left (by simpa using hgt)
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
  | case3 result i j h =>
    refine ⟨inv, ?_⟩
    simp only
    omega

/-- `merge` returns a rearrangement of its inputs. -/
theorem merge_perm (left right : Array JS.Number) :
    (merge left right).toList.Perm (left.toList ++ right.toList) := by
  have := loop_perm left right #[] 0 0
  simp only [merge]
  generalize mergeLoop left right #[] 0 0 = p at this ⊢
  rcases p with ⟨r, i, j⟩
  rw [Array.toList_append, Array.toList_append, toList_extract_size, toList_extract_size]
  simpa using this

/-- `merge` of sorted arrays without NaN is sorted. -/
theorem merge_sorted {left right : Array JS.Number} (hl : Sorted left) (hr : Sorted right)
    (nl : NoNaN left) (nr : NoNaN right) : Sorted (merge left right) := by
  have := loop_invariant hl hr nl nr #[] 0 0 ⟨by simp, by simp⟩
  simp only [merge]
  generalize mergeLoop left right #[] 0 0 = p at this ⊢
  rcases p with ⟨r, i, j⟩
  obtain ⟨⟨hs, hrest⟩, hend⟩ := this
  dsimp only at hs hrest hend
  simp only [Sorted, Array.toList_append, toList_extract_size, List.append_assoc] at hrest ⊢
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨hs, ⟨hl.sublist (List.drop_sublist _ _), hr.sublist (List.drop_sublist _ _), ?_⟩,
    fun a ha b hb => hrest a ha b hb⟩
  intro a ha b hb
  rcases hend with h | h
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at ha
  · simp [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact h)] at hb

theorem sorted_of_size_le_one {xs : Array JS.Number} (h : xs.size ≤ 1) : Sorted xs := by
  rcases xs with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩⟩ <;> simp_all [Sorted]

/-- `mergeSort` returns a rearrangement of its input, NaN or not. -/
theorem mergeSort_perm (xs : Array JS.Number) : (mergeSort xs).toList.Perm xs.toList := by
  fun_induction mergeSort xs with
  | case1 xs h => rfl
  | case2 xs h mid left right ihl ihr =>
    refine (merge_perm _ _).trans ((ihl.append ihr).trans (List.Perm.of_eq ?_))
    simp only [Array.toList_extract, List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := xs.toList.drop mid) (by simp), List.take_append_drop]

theorem noNaN_of_perm {xs ys : Array JS.Number} (hp : xs.toList.Perm ys.toList) (hn : NoNaN ys) :
    NoNaN xs := fun b hb => hn b (Array.mem_def.mpr (hp.mem_iff.mp (Array.mem_def.mp hb)))

/-- `mergeSort` returns a sorted array, provided no element is NaN. -/
theorem mergeSort_sorted {xs : Array JS.Number} (hn : NoNaN xs) : Sorted (mergeSort xs) := by
  fun_induction mergeSort xs with
  | case1 xs h => exact sorted_of_size_le_one h
  | case2 xs h mid left right ihl ihr =>
    have nl : NoNaN (xs.extract 0 mid) := fun b hb => hn b (mem_of_mem_extract hb)
    have nr : NoNaN (xs.extract mid xs.size) := fun b hb => hn b (mem_of_mem_extract hb)
    exact merge_sorted (ihl nl) (ihr nr) (noNaN_of_perm (mergeSort_perm _) nl)
      (noNaN_of_perm (mergeSort_perm _) nr)

/-- The NaN input `[1, NaN, 0]` produces `[0, NaN, 1]`. -/
theorem mergeSort_with_nan : mergeSort #[ofNat 1, nan, ofNat 0] = #[ofNat 0, nan, ofNat 1] := by
  simp [mergeSort, merge, mergeLoop, lessThan_zero_nan, lessThan_nan_one, lessThan_zero_one]

theorem mergeSort_with_nan_unsorted : ¬ Sorted (mergeSort #[ofNat 1, nan, ofNat 0]) := by
  rw [mergeSort_with_nan]
  decide

end Sorting
