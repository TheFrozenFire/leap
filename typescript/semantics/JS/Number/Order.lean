import JS.Number.Proofs

namespace JS.Number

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

@[simp] theorem toRat?_negInf : toRat? negInf = none := by decide

@[simp] theorem toRat?_posInf : toRat? posInf = none := by decide

@[simp] theorem isNaN_negInf : isNaN negInf = false := by decide

@[simp] theorem isNaN_posInf : isNaN posInf = false := by decide

private theorem negInf_ne_posInf : negInf ≠ posInf := by decide

private theorem bits_eq_iff {x y : Number} : x.bits = y.bits ↔ x = y := by
  constructor
  · intro hb
    cases x; cases y; cases hb; rfl
  · exact congrArg Number.bits

/-- ECMA-262 §6.1.6.1.9: a defined comparison excludes every NaN payload in both operands. -/
theorem isNaN_of_lessThan {x y : Number} {b : Bool} (h : lessThan x y = some b) :
    x.isNaN = false ∧ y.isNaN = false := by
  unfold lessThan at h
  split at h
  · contradiction
  · rename_i hn
    simpa using hn

/-- ECMA-262 §6.1.6.1.9: reversing `lessThan` and testing for false gives a reflexive relation outside NaN. -/
theorem not_lessThan_refl {x : Number} (hx : x.isNaN = false) :
    lessThan x x = some false := by
  unfold lessThan
  simp only [hx, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases x.toRat? <;> simp

/-- ECMA-262 §6.1.6.1.9: reversing `lessThan` and testing for false gives a total relation outside NaN. -/
theorem not_lessThan_total {x y : Number} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    lessThan y x = some false ∨ lessThan x y = some false := by
  rcases nonNaN_cases hx with ⟨a, ha⟩ | rfl | rfl <;>
    rcases nonNaN_cases hy with ⟨b, hb⟩ | rfl | rfl <;>
    simp_all [lessThan, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  · exact (Rat.le_total (a := a) (b := b)).imp Rat.not_lt.mpr Rat.not_lt.mpr
  all_goals grind

/-- ECMA-262 §6.1.6.1.9: reversing `lessThan` and testing for false gives a transitive relation outside NaN. -/
theorem not_lessThan_trans {x y z : Number}
    (hx : x.isNaN = false) (hy : y.isNaN = false) (hz : z.isNaN = false)
    (hxy : lessThan y x = some false) (hyz : lessThan z y = some false) :
    lessThan z x = some false := by
  rcases nonNaN_cases hx with ⟨a, ha⟩ | rfl | rfl <;>
    rcases nonNaN_cases hy with ⟨b, hb⟩ | rfl | rfl <;>
    rcases nonNaN_cases hz with ⟨c, hc⟩ | rfl | rfl <;>
    simp_all [lessThan, bits_eq_iff, negInf_ne_posInf, Ne.symm negInf_ne_posInf]
  · exact Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp hxy) (Rat.not_lt.mp hyz))
  all_goals grind

end JS.Number
