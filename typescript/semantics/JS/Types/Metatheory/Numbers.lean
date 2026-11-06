import JS.Types.Ty

namespace JS.Number

theorem bits_eq_iff (x y : Number) : x.bits = y.bits ↔ x = y := by
  cases x; cases y; simp

theorem equal_not_nan {x y : Number} (h : equal x y = true) :
    x.isNaN = false ∧ y.isNaN = false := by
  unfold equal at h
  split at h
  · contradiction
  · rename_i hn
    simpa using hn

theorem equal_rat {x y : Number} (h : equal x y = true) : x.toRat? = y.toRat? := by
  obtain ⟨hx, hy⟩ := equal_not_nan h
  simp only [equal, hx, hy, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : x.toRat? <;> cases hs : y.toRat? <;> simp_all [bits_eq_iff]

theorem equal_symm (x y : Number) : equal x y = equal y x := by
  simp only [equal, Bool.or_comm]
  cases x.toRat? <;> cases y.toRat? <;> simp [BEq.comm]

theorem equal_refl {x : Number} (h : x.isNaN = false) : equal x x = true := by
  simp only [equal, h, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases x.toRat? <;> simp

theorem equal_trans {x y z : Number} (hxy : equal x y = true) (hyz : equal y z = true) :
    equal x z = true := by
  obtain ⟨hx, _⟩ := equal_not_nan hxy
  obtain ⟨_, hz⟩ := equal_not_nan hyz
  have hrxy := equal_rat hxy
  have hryz := equal_rat hyz
  simp only [equal, hx, hz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases hr : x.toRat? with
  | some r => simp [← hrxy, ← hryz, hr]
  | none =>
    have hy : y.toRat? = none := hrxy ▸ hr
    have hz' : z.toRat? = none := hryz ▸ hy
    simp only [equal, hx, (equal_not_nan hxy).2, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, hr, hy, beq_iff_eq] at hxy
    simp only [equal, (equal_not_nan hyz).1, hz, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, hy, hz', beq_iff_eq] at hyz
    simpa only [hr, hz', beq_iff_eq] using hxy.trans hyz

theorem isNatValued_eq_of_equal {x y : Number} (h : equal x y = true) :
    JS.Types.Number.isNatValued x = JS.Types.Number.isNatValued y := by
  simp only [JS.Types.Number.isNatValued, equal_rat h]

private theorem decoded_zero (s : Nat) (t : Int) (negative : Bool)
    (h : (if t < 0 then mkRat (if negative then -(s : Int) else s) (2 ^ t.natAbs)
      else (((if negative then -(s : Int) else s) * (2 ^ t.toNat : Nat) : Int) : Rat)) = 0) :
    s = 0 := by
  split at h
  · have hn := (Rat.mkRat_eq_zero (Nat.ne_of_gt (Nat.two_pow_pos _))).mp h
    cases negative <;> simp_all
  · simp only [Rat.intCast_eq_zero_iff, Int.mul_eq_zero] at h
    have hp : ((2 ^ t.toNat : Nat) : Int) ≠ 0 := by
      simp only [ne_eq, Int.natCast_eq_zero]
      exact Nat.ne_of_gt (Nat.two_pow_pos _)
    rcases h with h | h
    · cases negative <;> simp_all
    · exact False.elim (hp h)

theorem isZero_of_rat_zero {x : Number} (h : x.toRat? = some 0) : x.isZero = true := by
  unfold toRat? at h
  split at h
  · simp only [Option.some.injEq] at h
    have hs := decoded_zero _ _ _ h
    change (x.magnitude == 0) = true
    rw [beq_iff_eq]
    split at hs
    · rename_i he
      simp only [beq_iff_eq] at he
      omega
    · omega
  · contradiction

theorem eq_zero_of_isZero {x : Number} (h : x.isZero = true) :
    x = .posZero ∨ x = .negZero := by
  have hm : x.bits.toNat % 2^63 = 0 := by simpa [isZero, magnitude] using h
  have hb := x.bits.toFin.isLt
  change x.bits.toNat < 2^64 at hb
  have : x.bits.toNat = 0 ∨ x.bits.toNat = 2^63 := by omega
  rcases this with h0 | h1
  · left; cases x; congr 1; exact UInt64.toNat_inj.mp h0
  · right; cases x; congr 1; exact UInt64.toNat_inj.mp h1

theorem rat_zero_iff {x : Number} : x.toRat? = some 0 ↔ x.isZero = true := by
  constructor
  · exact isZero_of_rat_zero
  · intro h
    rcases eq_zero_of_isZero h with rfl | rfl <;> simp

theorem isZero_eq_of_equal {x y : Number} (h : equal x y = true) : x.isZero = y.isZero := by
  apply Bool.eq_iff_iff.mpr
  rw [← rat_zero_iff, ← rat_zero_iff, equal_rat h]

theorem equal_self {x : Number} (hx : x.isNaN = false) : Number.equal x x = true := by
  unfold Number.equal
  simp only [hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

theorem equal_posZero_of_isZero {x : Number} (h : x.isZero = true) :
    Number.equal x .posZero = true := by
  rcases Number.eq_zero_of_isZero h with rfl | rfl <;>
    simp [Number.equal, Number.toRat?_posZero, Number.toRat?_negZero] <;> decide

end JS.Number
