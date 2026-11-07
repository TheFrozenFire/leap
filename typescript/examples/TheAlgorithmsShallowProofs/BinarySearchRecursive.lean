import TheAlgorithmsShallow.BinarySearch
import Sorting.Order

namespace TheAlgorithmsShallowProofs.BinarySearchRecursive

open JS JS.Number JS.Shallow

private theorem nonNaN_cases {x : Number} (hx : x.isNaN = false) :
    (∃ r, x.toRat? = some r) ∨ x = negInf ∨ x = posInf := by
  by_cases hf : x.isFinite = true
  · left
    simp only [toRat?, hf, ↓reduceIte]
    exact ⟨_, rfl⟩
  · right
    have hm : x.magnitude = 0x7ff0000000000000 := by
      simp only [isFinite, isNaN, decide_eq_true_eq, decide_eq_false_iff_not] at hf hx
      omega
    have hb := x.bits.toFin.isLt
    simp only [UInt64.size] at hb
    have hbits : x.bits.toNat = 0xfff0000000000000 ∨
        x.bits.toNat = 0x7ff0000000000000 := by
      unfold magnitude at hm
      change x.bits.toNat < 2^64 at hb
      omega
    rcases hbits with h | h
    · left
      cases x
      congr 1
      exact UInt64.toNat_inj.mp h
    · right
      cases x
      congr 1
      exact UInt64.toNat_inj.mp h

private theorem negInf_ne_posInf : negInf ≠ posInf := by decide

private theorem bits_eq_iff {x y : Number} : x.bits = y.bits ↔ x = y := by
  constructor
  · intro hb
    cases x; cases y; cases hb; rfl
  · exact congrArg Number.bits

/-- `a < b <= c` gives `a < c` for NaN-free Numbers. -/
private theorem lt_of_lt_of_le {a b c : Number}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : c.isNaN = false)
    (hab : lessThan a b = some true) (hbc : lessThan c b = some false) : lessThan a c = some true := by
  rcases nonNaN_cases ha with ⟨x, hx⟩ | rfl | rfl <;>
    rcases nonNaN_cases hb with ⟨y, hy⟩ | rfl | rfl <;>
    rcases nonNaN_cases hc with ⟨z, hz⟩ | rfl | rfl <;>
    simp_all [lessThan, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  all_goals grind [toRat?_posInf, toRat?_negInf]

/-- `a <= b < c` gives `a < c` for NaN-free Numbers. -/
private theorem lt_of_le_of_lt {a b c : Number}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : c.isNaN = false)
    (hab : lessThan b a = some false) (hbc : lessThan b c = some true) : lessThan a c = some true := by
  rcases nonNaN_cases ha with ⟨x, hx⟩ | rfl | rfl <;>
    rcases nonNaN_cases hb with ⟨y, hy⟩ | rfl | rfl <;>
    rcases nonNaN_cases hc with ⟨z, hz⟩ | rfl | rfl <;>
    simp_all [lessThan, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  all_goals grind [toRat?_posInf, toRat?_negInf]

/-- Numbers related by `<` are not strictly equal. -/
private theorem not_equal_of_lt {a b : Number} (h : lessThan a b = some true) :
    equal a b = false ∧ equal b a = false := by
  obtain ⟨ha, hb⟩ := isNaN_of_lessThan h
  rcases nonNaN_cases ha with ⟨x, hx⟩ | rfl | rfl <;>
    rcases nonNaN_cases hb with ⟨y, hy⟩ | rfl | rfl <;>
    simp_all [lessThan, equal, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  all_goals grind [toRat?_posInf, toRat?_negInf]

/-- NaN-free Numbers are related by `<` one way, the other way, or strictly equal. -/
private theorem lt_of_not_lt_of_not_equal {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h1 : lessThan a b ≠ some true) (h2 : equal b a = false) : lessThan b a = some true := by
  rcases nonNaN_cases ha with ⟨x, hx⟩ | rfl | rfl <;>
    rcases nonNaN_cases hb with ⟨y, hy⟩ | rfl | rfl <;>
    simp_all [lessThan, equal, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  all_goals grind [toRat?_posInf, toRat?_negInf]

/-- `a[i] <= a[j]` in a sorted NaN-free array for `i ≤ j`. -/
private theorem sorted_le {a : Array Number} (hs : Sorting.Sorted a) (hn : Sorting.NoNaN a) {i j : Nat}
    (hij : i ≤ j) (hj : j < a.size) : lessThan a[j] a[i] = some false := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · have := List.Pairwise.rel_getElem_of_lt (R := Sorting.le) (l := a.toList)
      (by simpa using Nat.lt_trans h hj) (by simpa using hj) hs h
    simpa using this
  · exact not_lessThan_refl (hn _ (Array.getElem_mem _))

private theorem idx_of_lt {a : Array Number} {k : Int} (h0 : 0 ≤ k) (h : k < a.size) :
    idx a k = some a[k.toNat] := by
  unfold idx; rw [dite_eq_left_of_eq_true (eq_true ⟨h0, by omega⟩)]

private theorem idx_of_ge {a : Array Number} {k : Int} (h : a.size ≤ k) : idx a k = none := by
  unfold idx; rw [dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem read_of_bound {a : Array Number} {k : Int} (h0 : 0 ≤ k) (h : k < 2^32 - 1) :
    Shallow.read a k = some (idx a k) := by
  unfold Shallow.read; simp [h0, show k < 4294967295 by omega]

private theorem toNum_number (x : Number) : Numeric.toNum x = x := rfl

private theorem toNum_read (x : Option Number) : Numeric.toNum x = num x := rfl

private theorem num_some (x : Number) : num (some x) = x := rfl

private theorem lt_nan (x : Number) : lt x nan = false := by
  have : nan.isNaN = true := by decide
  simp [lt, lessThan, this]

/-- `r` is a correct result of a search for `t` in `a`: an index of an element strictly equal to `t`, or `null`
when no element is. -/
def Correct (a : Array Number) (t : Number) (r : Option Int) : Prop :=
  (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < a.size, equal a[i.toNat] t = true) ∧
  (r = none → ∀ x ∈ a, equal x t = false)

private theorem correct_none {a : Array Number} {t : Number}
    (h : ∀ i (hi : i < a.size), equal a[i] t = false) : Correct a t none := by
  refine ⟨by simp, fun _ x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact h i hi

/-- The model on a window `[s, e]` of a sorted NaN-free array, where every element left of the window is
below `t` and every element right of it is above `t`. -/
theorem window (a : Array Number) (t : Number) (hsorted : Sorting.Sorted a) (hnan : Sorting.NoNaN a)
    (ht : t.isNaN = false) (hsize : a.size ≤ 2^30) (n : Nat) :
    ∀ s e : Int, (e - s + 1).toNat < n → 0 ≤ s → s ≤ e + 1 → e < a.size →
      (∀ i (hi : i < a.size), (i : Int) < s → lessThan a[i] t = some true) →
      (∀ i (hi : i < a.size), e < i → lessThan t a[i] = some true) →
      ∃ r, «binarySearchRecursive» a t s e = some r ∧ Correct a t r := by
  induction n with
  | zero => intro s e h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro s e hμ hs hse he hlo hhi
  rw [«binarySearchRecursive»]
  by_cases h0 : a.size = 0
  · refine ⟨none, ?_, correct_none fun i hi => absurd hi (by omega)⟩
    simp [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, len, h0]
  simp only [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.step, SM.retWith,
    SM.skip, len]
  have hne : a ≠ #[] := by rintro rfl; exact h0 rfl
  have hrs := read_of_bound (a := a) hs (by omega)
  by_cases hc1 : lt t (num (idx a s)) = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_read, hne, hrs, hc1]
    have hsl : s < a.size := by
      refine Int.not_le.mp fun h => ?_
      rw [idx_of_ge h, num, lt_nan] at hc1
      exact Bool.false_ne_true hc1
    rw [idx_of_lt hs hsl] at hc1
    simp only [num, lt, beq_iff_eq] at hc1
    refine correct_none fun i hi => ?_
    by_cases his : (i : Int) < s
    · exact (not_equal_of_lt (hlo i hi his)).1
    · exact (not_equal_of_lt (lt_of_lt_of_le ht (hnan _ (Array.getElem_mem _)) (hnan _ (Array.getElem_mem _))
        hc1 (sorted_le hsorted hnan (by omega) hi))).2
  have he0 : 0 ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    have hs0 : s = 0 := by omega
    subst hs0
    rw [idx_of_lt (Int.le_refl 0) (by omega)] at hc1
    have := hhi 0 (by omega) (by omega)
    simp [num, lt, this] at hc1
  have hel : e.toNat < a.size := by omega
  have hre := read_of_bound (a := a) he0 (by omega)
  rw [idx_of_lt he0 he] at hre
  by_cases hc2 : gt t a[e.toNat] = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_read, num_some, hne, hrs, hc1, hre, hc2]
    simp only [gt, beq_iff_eq] at hc2
    refine correct_none fun i hi => ?_
    by_cases hie : e < i
    · exact (not_equal_of_lt (hhi i hi hie)).2
    · exact (not_equal_of_lt (lt_of_le_of_lt (hnan _ (Array.getElem_mem _)) (hnan _ (Array.getElem_mem _)) ht
        (sorted_le hsorted hnan (by omega) hel) hc2)).1
  have hse' : s ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    by_cases hsl : s < a.size
    · rw [idx_of_lt hs hsl] at hc1
      have := hhi s.toNat (by omega) (by omega)
      simp [num, lt, this] at hc1
    · have := hlo e.toNat hel (by omega)
      simp [gt, this] at hc2
  obtain ⟨m, hm⟩ : ∃ m, (s + e) / 2 = m := ⟨_, rfl⟩
  have hadd : iadd s e = some (s + e) := by unfold iadd safe; simp only [ite_eq_left_iff]; omega
  have hsar : isar1 (s + e) = some m := by unfold isar1; rw [← hm]; simp only [ite_eq_left_iff]; omega
  have hml : m.toNat < a.size := by omega
  have hrm := read_of_bound (a := a) (k := m) (by omega) (by omega)
  rw [idx_of_lt (by omega) (by omega)] at hrm
  by_cases hc3 : equal a[m.toNat] t = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_read, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3]
    exact ⟨fun i hi => by cases hi; exact ⟨by omega, hml, hc3⟩, by simp⟩
  have hnm : a[m.toNat].isNaN = false := hnan _ (Array.getElem_mem _)
  by_cases hc5 : lt t a[m.toNat] = true
  · have hsub : isub m 1 = some (m - 1) := by unfold isub safe; simp only [ite_eq_left_iff]; omega
    have hμ' : «binarySearchRecursive».measure a t s (m - 1) < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan t a[m.toNat] = some true := by simpa [lt] using hc5
    obtain ⟨r, hr, hcr⟩ := ih s (m - 1) (by omega) hs (by omega) (by omega) hlo fun i hi him =>
      lt_of_lt_of_le ht hnm (hnan _ (Array.getElem_mem _)) hlt (sorted_le hsorted hnan (by omega) hi)
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_read, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hsub, hμ', hr]
  · have hinc : iadd m 1 = some (m + 1) := by unfold iadd safe; simp only [ite_eq_left_iff]; omega
    have hμ' : «binarySearchRecursive».measure a t (m + 1) e < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan a[m.toNat] t = some true :=
      lt_of_not_lt_of_not_equal ht hnm (by simpa [lt] using hc5) (by simpa using hc3)
    obtain ⟨r, hr, hcr⟩ := ih (m + 1) e (by omega) (by omega) (by omega) he (fun i hi him =>
      lt_of_le_of_lt (hnan _ (Array.getElem_mem _)) hnm ht (sorted_le hsorted hnan (by omega) hml) hlt) hhi
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_read, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hinc, hμ', hr]

/-- `binarySearchRecursive(array, target, 0, array.length - 1)` on a sorted NaN-free array of at most `2^30`
elements and a non-NaN target returns an index of an element strictly equal to the target, or `null` when no
element is. -/
theorem binarySearchRecursive_correct (array : Array Number) (target : Number)
    (hsorted : Sorting.Sorted array) (hnan : Sorting.NoNaN array) (htarget : target.isNaN = false)
    (hsize : array.size ≤ 2^30) :
    ∃ r, «binarySearchRecursive» array target 0 (array.size - 1) = some r ∧
      (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < array.size, equal array[i.toNat] target = true) ∧
      (r = none → ∀ x ∈ array, equal x target = false) :=
  window array target hsorted hnan htarget hsize _ 0 (array.size - 1) (Nat.lt_succ_self _) (Int.le_refl 0)
    (by omega) (by omega) (fun _ _ hi => absurd hi (by omega)) (fun _ hi hi' => absurd hi' (by omega))

end TheAlgorithmsShallowProofs.BinarySearchRecursive
