import JS.Types.Metatheory.Facts
import JS.Types.Metatheory.Numbers

namespace JS.Types

theorem bound_of_lessThan {i len : Number} {n size : Nat}
    (hi : i.toRat? = some (n : Rat)) (hl : len.toRat? = some (size : Rat))
    (htest : Number.lessThan i len = some true) : n < size := by
  simp only [Number.lessThan, Number.isNaN_of_toRat? hi, Number.isNaN_of_toRat? hl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hi, hl, Option.some.injEq,
    decide_eq_true_eq] at htest
  exact Rat.natCast_lt_natCast.mp htest

theorem positive_length_of_not_zero {len zero : Number} {size : Nat}
    (hl : len.toRat? = some (size : Rat)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number len) (.number zero) = false) : 0 < size := by
  cases size with
  | zero =>
    have hz' : zero.toRat? = some 0 := Number.rat_zero_iff.mpr hz
    simp only [isStrictlyEqual, Number.equal, Number.isNaN_of_toRat? hl,
      Number.isNaN_of_toRat? hz', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hl, hz'] at htest
    contradiction
  | succ n => omega

/-- A successful numerical bounds test adds the fact used by indexed reads. -/
theorem EnvMatches.boundLt {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {i : Idx} {a : String}
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size n : Nat} {w : Bool} {iv len : Number}
    (ha : BindingAt s env a la ba) (hv : ba.value = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hi : EnvMatches.IdxValue s env i n) (hiv : iv.toRat? = some (n : Rat))
    (hlen : len.toRat? = some (size : Rat)) (htest : Number.lessThan iv len = some true) :
    EnvMatches W s env Γ σ (some (Φ.addBound i a)) :=
  h.addBound ⟨la, ba, loc, size, w, n, ha, hv, ho, hi, bound_of_lessThan hiv hlen htest⟩

/-- A nonzero array length establishes the bound for index zero. -/
theorem EnvMatches.lengthNeZero {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {a : String}
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size : Nat} {w : Bool} {len zero : Number}
    (ha : BindingAt s env a la ba) (hv : ba.value = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hlen : len.toRat? = some (size : Rat)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number len) (.number zero) = false) :
    EnvMatches W s env Γ σ (some (Φ.addBound (.lit 0) a)) :=
  h.addBound ⟨la, ba, loc, size, w, 0, ha, hv, ho, rfl,
    positive_length_of_not_zero hlen hz htest⟩

end JS.Types
