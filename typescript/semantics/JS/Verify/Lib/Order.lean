import JS.Verify.Lib.Number

namespace JS.Verify.Lib

/-- JavaScript's `a <= b` is true precisely when `Number::lessThan(b, a)` is false. -/
abbrev le (a b : JS.Number) : Prop := JS.Number.lessThan b a = some false

/-- JavaScript's `<=` is reflexive for every Number except NaN. -/
theorem le_refl {a : JS.Number} (ha : a.isNaN = false) : le a a :=
  JS.Number.not_lessThan_refl ha

/-- JavaScript's `<=` is transitive whenever both comparisons are true. -/
theorem le_trans {a b c : JS.Number} (hab : le a b) (hbc : le b c) : le a c := by
  obtain ⟨hb, ha⟩ := JS.Number.isNaN_of_lessThan hab
  obtain ⟨hc, _⟩ := JS.Number.isNaN_of_lessThan hbc
  exact JS.Number.not_lessThan_trans ha hb hc hab hbc

/-- JavaScript's `<=` is total when neither Number is NaN. -/
theorem le_total {a b : JS.Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    le a b ∨ le b a := JS.Number.not_lessThan_total ha hb

grind_pattern le_total => JS.Number.lessThan a b

/-- Every earlier element compares `<=` every later element in JavaScript. -/
def Sorted (xs : Array JS.Number) : Prop := xs.toList.Pairwise le

instance : DecidablePred Sorted := fun _ => inferInstanceAs (Decidable (List.Pairwise _ _))

/-- No array element has a NaN encoding, regardless of its sign or payload. -/
def NoNaN (xs : Array JS.Number) : Prop := ∀ x ∈ xs, x.isNaN = false

/-! How the sorts' contracts state these: index quantifiers, and the `isSorted` test of adjacent elements. -/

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

theorem sorted_of_size_le_one {xs : Array JS.Number} (h : xs.size ≤ 1) : Sorted xs := by
  rcases xs with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩⟩ <;> simp_all [Sorted]

theorem noNaN_of_perm {xs ys : Array JS.Number} (hp : xs.toList.Perm ys.toList) (hn : NoNaN ys) :
    NoNaN xs := fun b hb => hn b (Array.mem_def.mpr (hp.mem_iff.mp (Array.mem_def.mp hb)))

/-- `forall(i, i < xs.length, !Number.isNaN(xs[i]))`. -/
theorem noNaN_iff {xs : Array JS.Number} : (∀ i (h : i < xs.size), ¬xs[i].isNaN = true) ↔ NoNaN xs := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    simpa using h i hi
  · intro h i hi
    simp [h _ (Array.getElem_mem hi)]

/-- `forall(i, i < xs.length, !Number.isNaN(xs[i]))`, with the contract's reads `xs[i]!`. -/
theorem noNaN_bang_iff {xs : Array JS.Number} : (∀ i : Nat, i < xs.size → (!xs[i]!.isNaN) = true) ↔ NoNaN xs := by
  rw [← noNaN_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · simpa [getElem!_pos xs i hi] using h i hi
  · simpa [getElem!_pos xs i hi] using h i hi

/-- `forall(a, a < xs.length, forall(b, a < b && b < xs.length, xs[a] <= xs[b]))`, with the contract's reads `xs[k]!` and its range curried. -/
theorem sorted_bang_iff {xs : Array JS.Number} :
    (∀ a : Nat, a < xs.size → ∀ b : Nat, a < b → b < xs.size → JS.Number.lessThan xs[b]! xs[a]! = some false) ↔ Sorted xs := by
  unfold Sorted
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b ha hb hab
    simpa [getElem!_pos xs a (by simpa using ha), getElem!_pos xs b (by simpa using hb)] using h a (by simpa using ha) b hab (by simpa using hb)
  · intro h a ha b hab hb
    have := h a b (by simpa using ha) (by simpa using hb) hab
    simp only [Array.getElem_toList, le] at this
    simpa [getElem!_pos xs a ha, getElem!_pos xs b hb] using this

/-- Tests with the equations of the contracts' `isSorted` and `isSortedFrom`, which compare adjacent elements, decide `Sorted`. -/
theorem isSorted_iff {isSortedFrom : JS.Number → Array JS.Number → Bool} {isSorted : Array JS.Number → Bool}
    (eqFrom : ∀ x xs, isSortedFrom x xs = if h : xs.size = 0 then true else
      if _ : JS.Number.lessThan xs[0] x = some false then isSortedFrom xs[0] (xs.extract 1 xs.size) else false)
    (eq : ∀ xs, isSorted xs = if h : xs.size = 0 then true else isSortedFrom xs[0] (xs.extract 1 xs.size))
    (xs : Array JS.Number) : isSorted xs = true ↔ Sorted xs := by
  have from_iff : ∀ x xs, isSortedFrom x xs = true ↔ (x :: xs.toList).Pairwise le := by
    intro x xs
    generalize hn : xs.size = n
    induction n using Nat.strongRecOn generalizing x xs with
    | _ n ih =>
      rw [eqFrom]
      by_cases h0 : xs.size = 0
      · simp [h0, List.eq_nil_of_length_eq_zero (show xs.toList.length = 0 by simpa using h0)]
      have hl := toList_head_tail h0
      simp only [h0, ↓reduceDIte]
      rw [hl, List.pairwise_cons]
      split
      · rename_i hle
        rw [ih _ (by simp; omega) _ _ rfl]
        refine ⟨fun hs => ⟨fun b hb => ?_, hs⟩, fun hs => hs.2⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hle
        · exact le_trans hle ((List.pairwise_cons.mp hs).1 b hb)
      · rename_i hgt
        simp only [Bool.false_eq_true, false_iff, not_and]
        exact fun h1 => absurd (h1 _ List.mem_cons_self) hgt
  rw [eq]
  by_cases h0 : xs.size = 0
  · simp only [h0, ↓reduceDIte, true_iff]
    exact sorted_of_size_le_one (by omega)
  · simp only [h0, ↓reduceDIte]
    rw [from_iff, Sorted, toList_head_tail h0]

/-- The models of the contracts' `isSorted` and `isSortedFrom`, which compare adjacent elements and return `some` of a Boolean, decide `Sorted`. -/
theorem isSorted_some_iff {isSortedFrom : JS.Number → Array JS.Number → Option Bool} {isSorted : Array JS.Number → Option Bool}
    (eqFrom : ∀ x xs, isSortedFrom x xs = if h : xs.size = 0 then some true else
      if JS.Number.lessThan xs[0] x = some false then isSortedFrom xs[0] (xs.extract 1 xs.size) else some false)
    (eq : ∀ xs, isSorted xs = if h : xs.size = 0 then some true else isSortedFrom xs[0] (xs.extract 1 xs.size))
    (xs : Array JS.Number) : isSorted xs = some true ↔ Sorted xs := by
  have total : ∀ x xs, isSortedFrom x xs = some ((isSortedFrom x xs).getD false) := by
    intro x xs
    generalize hn : xs.size = n
    induction n using Nat.strongRecOn generalizing x xs with
    | _ n ih =>
      rw [eqFrom]
      by_cases h0 : xs.size = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        split
        · exact ih _ (by simp; omega) _ _ rfl
        · rfl
  have h := isSorted_iff (isSortedFrom := fun x xs => (isSortedFrom x xs).getD false)
    (isSorted := fun xs => (isSorted xs).getD false)
    (fun x xs => by
      show (isSortedFrom x xs).getD false = _
      rw [eqFrom]
      by_cases h0 : xs.size = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        split <;> rfl)
    (fun xs => by
      show (isSorted xs).getD false = _
      rw [eq]
      by_cases h0 : xs.size = 0 <;> simp [h0]) xs
  rw [← h]
  have hs : isSorted xs = some ((isSorted xs).getD false) := by
    rw [eq]
    by_cases h0 : xs.size = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      exact total _ _
  rw [hs]
  simp

end JS.Verify.Lib

namespace JS

@[ts_simp] theorem JSString.length_mk (units : List UInt16) : (JSString.mk units).length = units.length := rfl

/-- What `const [head, ...tail] = xs` takes apart, put back together. -/
@[ts_simp] theorem head_append_tail {α : Type} {xs : Array α} (h : xs.size ≠ 0) :
    #[xs[0]] ++ xs.extract 1 xs.size = xs := by
  rcases xs with ⟨_ | ⟨a, l⟩⟩
  · simp at h
  · simp

end JS

namespace JS.Verify.Lib

attribute [ts_simp] noNaN_bang_iff sorted_bang_iff

/-- The contract's no-NaN quantifier after Boolean simplification. -/
@[ts_simp] theorem noNaN_bang_false_iff {xs : Array JS.Number} :
    (∀ i : Nat, i < xs.size → xs[i]!.isNaN = false) ↔ NoNaN xs := by
  simpa using (noNaN_bang_iff (xs := xs))

@[ts_simp] theorem sorted_empty : Sorted #[] := by simp [Sorted]

@[ts_simp] theorem noNaN_empty : NoNaN #[] := by simp [NoNaN]

end JS.Verify.Lib
