import JS.Number

/-!
# Scaling a `Math.random` sample

`floor_mul_lt`: for a Number `x` with positive sign in `[0, 1)`, which is what `Math.random`
returns, and a natural `c` with `1 ≤ c ≤ 2^53`, `Math.floor(x * c)` is a natural below `c`. The
product is rounded to nearest; it stays below `c` because `x ≤ 1 - 2^-53` keeps `x * c` more than
half a unit in the last place below `c`.
-/

namespace JS.Number

/-! ## Natural numbers -/

theorem pow_mul_pow (a b : Nat) : 2^a * 2^b = 2^(a + b) := (Nat.pow_add 2 a b).symm

theorem two53 : (2 : Nat)^53 = 2 * 2^52 := by decide

/-- Cancelling a positive factor on the right of a strict inequality. -/
theorem lt_of_mul_lt_mul_right' {a b c : Nat} (h : a * c < b * c) : a < b :=
  Nat.lt_of_mul_lt_mul_right h

theorem le_of_mul_le_mul_right' {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  Nat.le_of_mul_le_mul_right h hc

/-- `roundQuotient a b` is the quotient or its successor. -/
theorem roundQuotient_cases (a b : Nat) :
    roundQuotient a b = a / b ∨ roundQuotient a b = a / b + 1 := by
  unfold roundQuotient
  dsimp only
  split <;> simp

/-- Below `M - 1/2`, the rounded quotient is below `M`. -/
theorem roundQuotient_lt {a b M : Nat} (hb : 0 < b) (h : 2 * a + b < 2 * b * M) : roundQuotient a b < M := by
  have hdm := Nat.div_add_mod a b
  have hml := Nat.mod_lt a hb
  have hq : a / b < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    have : b * (a / b) ≤ a := Nat.mul_div_le a b
    have h2 : 2 * (b * (a / b)) < 2 * (b * M) := by
      have : 2 * b * M = 2 * (b * M) := Nat.mul_assoc 2 b M
      omega
    rw [Nat.mul_comm (a / b) b, Nat.mul_comm M b]; omega
  rcases roundQuotient_cases a b with h1 | h1
  · rw [h1]; exact hq
  · rw [h1]
    by_cases hlt : a / b + 1 < M
    · exact hlt
    · exfalso
      have heq : a / b + 1 = M := by omega
      unfold roundQuotient at h1
      dsimp only at h1
      split at h1
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
        have hbm : b * M = b * (a / b) + b := by rw [← heq, Nat.mul_add, Nat.mul_one]
        have : 2 * b * M = 2 * (b * M) := Nat.mul_assoc 2 b M
        rcases hc with hc | ⟨hc, -⟩ <;> omega
      · omega

/-- The rounded quotient is at most the successor of the quotient. -/
theorem roundQuotient_le_succ (a b : Nat) : roundQuotient a b ≤ a / b + 1 := by
  rcases roundQuotient_cases a b with h | h <;> omega

theorem roundQuotient_ge (a b : Nat) : a / b ≤ roundQuotient a b := by
  rcases roundQuotient_cases a b with h | h <;> omega

/-- A quotient at least `k` from `k * b ≤ a`. -/
theorem le_div_of_mul_le {a b k : Nat} (hb : 0 < b) (h : k * b ≤ a) : k ≤ a / b :=
  (Nat.le_div_iff_mul_le hb).2 h

/-- A quotient below `k` from `a < k * b`. -/
theorem div_lt_of_lt_mul' {a b k : Nat} (h : a < k * b) : a / b < k :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-! ## The exponent of a fraction -/

/-- The exponent `ofRat` uses for the positive fraction `n / d`: the floor of its binary
logarithm. -/
def expOf (n d : Nat) : Int :=
  if (scaleFraction n d (-((n.log2 : Int) - (d.log2 : Int)))).fst <
      (scaleFraction n d (-((n.log2 : Int) - (d.log2 : Int)))).snd
  then (n.log2 : Int) - (d.log2 : Int) - 1 else (n.log2 : Int) - (d.log2 : Int)

theorem log2_bounds {n : Nat} (hn : 0 < n) : 2^n.log2 ≤ n ∧ n < 2 * 2^n.log2 := by
  refine ⟨Nat.log2_self_le (by omega), ?_⟩
  have := Nat.lt_log2_self (n := n)
  rw [Nat.pow_succ] at this; omega

/-- For a positive fraction `n / d` below `2^53`, `ofRat`'s exponent `E` is at most 52 and
`n / d * 2^(52 - E)` lies in `[2^52, 2^53)`. -/
theorem expOf_spec {n d : Nat} (hn : 0 < n) (hd : 0 < d) (hlt : n < 2^53 * d) :
    expOf n d ≤ 52 ∧ ∀ u : Nat, (u : Int) = 52 - expOf n d → 2^52 * d ≤ n * 2^u ∧ n * 2^u < 2^53 * d := by
  obtain ⟨hn1, hn2⟩ := log2_bounds hn
  obtain ⟨hd1, hd2⟩ := log2_bounds hd
  generalize hL : n.log2 = L at hn1 hn2
  generalize hM : d.log2 = M at hd1 hd2
  unfold expOf
  rw [hL, hM]
  by_cases hLM : M < L
  · -- the fraction is at least 2: `d` is scaled by `2^g`
    obtain ⟨g, rfl⟩ : ∃ g, L = M + g := ⟨L - M, by omega⟩
    have hsc : scaleFraction n d (-(((M + g : Nat) : Int) - (M : Int))) = (n, d * 2^g) := by
      simp only [scaleFraction]
      have : -(((M + g : Nat) : Int) - (M : Int)) < 0 := by omega
      simp only [this, ↓reduceIte, Prod.mk.injEq, true_and]
      congr; omega
    rw [hsc]
    simp only
    have hpow : 2^(M + g) = 2^M * 2^g := Nat.pow_add 2 M g
    -- `d * 2^g < 2 * n` and `n < 2 * (d * 2^g)`
    have h1 : d * 2^g < 2 * n := by
      have : d * 2^g < 2 * 2^M * 2^g := Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos g)
      rw [Nat.mul_assoc, ← hpow] at this; omega
    have h2 : n < 2 * (d * 2^g) := by
      have : 2^M * 2^g ≤ d * 2^g := Nat.mul_le_mul_right _ hd1
      rw [← hpow] at this; omega
    by_cases hab : n < d * 2^g
    · simp only [hab, ↓reduceIte]
      -- `E = g - 1`, `u = 53 - g`
      have hg : g ≤ 53 := by
        refine Nat.le_of_not_lt fun hc => ?_
        have : 2^54 ≤ 2^g := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2^54 * d ≤ 2^g * d := Nat.mul_le_mul_right d this
        have : 2^(M + g) ≤ n := hn1
        have : d < 2 * 2^M := hd2
        have h4 : 2^g * d < 2^g * (2 * 2^M) := Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos g)
        have h5 : 2^g * (2 * 2^M) = 2 * 2^(M + g) := by rw [hpow]; ac_rfl
        omega
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u + g = 53 := by omega
      have hp : 2^u * 2^g = 2^53 := by rw [pow_mul_pow, hu']
      constructor
      · apply le_of_mul_le_mul_right' (Nat.two_pow_pos g)
        calc 2^52 * d * 2^g = 2^52 * (d * 2^g) := Nat.mul_assoc _ _ _
          _ ≤ 2^52 * (2 * n) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^u * 2^g := by rw [Nat.mul_assoc, hp]; omega
      · apply lt_of_mul_lt_mul_right' (c := 2^g)
        calc n * 2^u * 2^g = n * 2^53 := by rw [Nat.mul_assoc, hp]
          _ < d * 2^g * 2^53 := Nat.mul_lt_mul_of_pos_right hab (by decide)
          _ = 2^53 * d * 2^g := by ac_rfl
    · simp only [hab, ↓reduceIte]
      have hab' : d * 2^g ≤ n := by omega
      -- `E = g`, `u = 52 - g`
      have hg : g ≤ 52 := by
        refine Nat.le_of_not_lt fun hc => ?_
        have : 2^53 ≤ 2^g := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2^53 * d ≤ 2^g * d := Nat.mul_le_mul_right d this
        rw [Nat.mul_comm (2^g) d] at this; omega
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u + g = 52 := by omega
      have hp : 2^u * 2^g = 2^52 := by rw [pow_mul_pow, hu']
      constructor
      · apply le_of_mul_le_mul_right' (Nat.two_pow_pos g)
        calc 2^52 * d * 2^g = 2^52 * (d * 2^g) := Nat.mul_assoc _ _ _
          _ ≤ 2^52 * n := Nat.mul_le_mul_left _ hab'
          _ = n * 2^u * 2^g := by rw [Nat.mul_assoc, hp]; omega
      · apply lt_of_mul_lt_mul_right' (c := 2^g)
        calc n * 2^u * 2^g = n * 2^52 := by rw [Nat.mul_assoc, hp]
          _ < 2 * (d * 2^g) * 2^52 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
          _ = 2^53 * d * 2^g := by rw [two53]; ac_rfl
  · -- the fraction is below 2: `n` is scaled by `2^h`
    obtain ⟨h, rfl⟩ : ∃ h, M = L + h := ⟨M - L, by omega⟩
    have hsc : scaleFraction n d (-((L : Int) - ((L + h : Nat) : Int))) = (n * 2^h, d) := by
      simp only [scaleFraction]
      have : ¬ (-((L : Int) - ((L + h : Nat) : Int)) < 0) := by omega
      simp only [this, ↓reduceIte, Prod.mk.injEq, and_true]
      congr; omega
    rw [hsc]
    simp only
    have hpow : 2^(L + h) = 2^L * 2^h := Nat.pow_add 2 L h
    have h1 : d < 2 * (n * 2^h) := by
      have : 2^L * 2^h ≤ n * 2^h := Nat.mul_le_mul_right _ hn1
      rw [← hpow] at this; omega
    have h2 : n * 2^h < 2 * d := by
      have : n * 2^h < 2 * 2^L * 2^h := Nat.mul_lt_mul_of_pos_right hn2 (Nat.two_pow_pos h)
      rw [Nat.mul_assoc, ← hpow] at this; omega
    by_cases hab : n * 2^h < d
    · simp only [hab, ↓reduceIte]
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u = 53 + h := by omega
      subst hu'
      rw [show 2^(53 + h) = 2^h * 2^53 from by rw [Nat.mul_comm]; exact Nat.pow_add 2 53 h, ← Nat.mul_assoc]
      constructor
      · calc 2^52 * d ≤ 2^52 * (2 * (n * 2^h)) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^h * 2^53 := by rw [two53]; ac_rfl
      · calc n * 2^h * 2^53 < d * 2^53 := Nat.mul_lt_mul_of_pos_right hab (by decide)
          _ = 2^53 * d := Nat.mul_comm _ _
    · simp only [hab, ↓reduceIte]
      refine ⟨by omega, fun u hu => ?_⟩
      have hu' : u = 52 + h := by omega
      subst hu'
      rw [show 2^(52 + h) = 2^h * 2^52 from by rw [Nat.mul_comm]; exact Nat.pow_add 2 52 h, ← Nat.mul_assoc]
      constructor
      · calc 2^52 * d ≤ 2^52 * (n * 2^h) := Nat.mul_le_mul_left _ (by omega)
          _ = n * 2^h * 2^52 := Nat.mul_comm _ _
      · calc n * 2^h * 2^52 < 2 * d * 2^52 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
          _ = 2^53 * d := by rw [two53]; ac_rfl

/-! ## Decoding -/

/-- ECMA-262 §6.1.6.1: unsigned finite binary64 decoding. -/
theorem toRat?_withSign_false (m : Nat) (h : m < 0x7ff0000000000000) :
    toRat? (withSign false m) =
      some (let e := m / 2^52
            let s : Nat := if e == 0 then m % 2^52 else m % 2^52 + 2^52
            let t : Int := ((if e == 0 then 1 else e : Nat) : Int) - 1075
            if t < 0 then mkRat (s : Int) (2^t.natAbs)
            else ((s : Int) * (2^t.toNat : Nat) : Int)) := by
  have h64 : m < 2^64 := by omega
  have h63 : m < 2^63 := by omega
  simp [toRat?, isFinite, magnitude, withSign,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h63, h, isNegative,
    show ¬ 2^63 ≤ m by omega]

/-- Doubling the numerator and the power of two of the denominator. -/
theorem mkRat_double (a : Int) (k : Nat) : mkRat (a * 2) (2^(k + 1)) = mkRat a (2^k) := by
  rw [Nat.pow_succ]
  exact Rat.mkRat_mul_right (by decide)

/-- The value of the magnitude `ofRat` builds from the scale `2^-t` and the rounded significand
`q`. -/
theorem toRat?_scaled {t q : Nat} (ht : t ≤ 1074) (hq : q ≤ 2^53) (hn : 2^52 ≤ q ∨ t = 1074) :
    toRat? (withSign false ((1074 - t) * 2^52 + q)) = some (mkRat q (2^t)) := by
  have hm : (1074 - t) * 2^52 + q < 0x7ff0000000000000 := by omega
  rw [toRat?_withSign_false _ hm]
  congr 1
  dsimp only
  generalize hM : (1074 - t) * 2^52 + q = m
  rcases Nat.lt_or_ge q (2^52) with hlo | hlo
  · -- a subnormal significand
    have hd : m / 2^52 = 0 := by omega
    have hr : m % 2^52 = q := by omega
    rw [hd, hr]
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · rw [show ((((1 : Nat) : Int) - 1075)).natAbs = t by omega]
    · omega
  rcases Nat.lt_or_ge q (2^53) with hhi | hhi
  · have hd : m / 2^52 = 1075 - t := by omega
    have hr : m % 2^52 + 2^52 = q := by omega
    have hb : (1075 - t == 0) = false := by simp; omega
    rw [hd]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hr]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · split
      · omega
      · rw [show ((((1075 - t : Nat) : Int) - 1075)).toNat = 0 by omega, h0]
        simp [Rat.mkRat_one]
    · split
      · rw [show ((((1075 - t : Nat) : Int) - 1075)).natAbs = t by omega]
      · omega
  · have hq' : q = 2^53 := by omega
    have hd : m / 2^52 = 1076 - t := by omega
    have hr : m % 2^52 + 2^52 = 2^52 := by omega
    have hb : (1076 - t == 0) = false := by simp; omega
    rw [hd]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hr, hq']
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · split
      · omega
      rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).toNat = 1 by omega, h0, ← Rat.mkRat_one]
        rw [Rat.mkRat_eq_iff (by decide) (by decide)]
        decide
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).toNat = 0 by omega, h0, ← Rat.mkRat_one]
        rw [Rat.mkRat_eq_iff (by decide) (by decide)]
        decide
    · split
      · rw [show ((((1076 - t : Nat) : Int) - 1075)).natAbs = t - 1 by omega]
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        rw [show k + 1 - 1 = k by omega, ← mkRat_double]
        congr 1
      · omega

/-! ## Rounding a positive fraction -/

theorem ofRat_eq_scaled {y : Rat} (hN : y.num.natAbs ≠ 0) (hD : y.den ≠ 1) (hpos : ¬ y.num < 0) :
    ofRat y = withSign false (Min.min ((Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52) + 1074).toNat * 2^52 +
      roundQuotient (scaleFraction y.num.natAbs y.den (-Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52))).1
        (scaleFraction y.num.natAbs y.den (-Max.max (-1074 : Int) (expOf y.num.natAbs y.den - 52))).2)
      0x7ff0000000000000) := by
  unfold ofRat
  simp only [Id.run, beq_iff_eq, hN, hD, hpos, false_and, ↓reduceIte, decide_false, Bool.and_eq_true, pure]
  rfl

/-- `ofRat` of a positive fraction below `2^53` that is not an integer: the fraction scaled by
`2^t` and rounded, at the exponent `-t`, which is the fraction's exponent less 52 unless that is
below the subnormal exponent `-1074`. -/
theorem ofRat_frac {y : Rat} (hN : y.num.natAbs ≠ 0) (hD : y.den ≠ 1) (hpos : ¬ y.num < 0)
    (hlt : y.num.natAbs < 2^53 * y.den) :
    ∃ t : Nat, t ≤ 1074 ∧ (2^52 * y.den ≤ y.num.natAbs * 2^t ∨ t = 1074) ∧
      y.num.natAbs * 2^t < 2^53 * y.den ∧
      ofRat y = withSign false ((1074 - t) * 2^52 + roundQuotient (y.num.natAbs * 2^t) y.den) := by
  rw [ofRat_eq_scaled hN hD hpos]
  generalize y.num.natAbs = N at hN hlt ⊢
  generalize hDd : y.den = Dd at hD hlt ⊢
  have hDpos : 0 < Dd := by rw [← hDd]; exact y.den_pos
  obtain ⟨hE, hu⟩ := expOf_spec (Nat.pos_of_ne_zero hN) hDpos hlt
  generalize expOf N Dd = E at hE hu ⊢
  obtain ⟨u, hu'⟩ : ∃ u : Nat, (u : Int) = 52 - E := ⟨(52 - E).toNat, by omega⟩
  obtain ⟨hlo, hhi⟩ := hu u hu'
  refine ⟨Min.min 1074 u, by omega, ?_, ?_, ?_⟩
  · rcases Nat.le_total u 1074 with h | h
    · left; rw [Nat.min_eq_right h]; exact hlo
    · right; exact Nat.min_eq_left h
  · rcases Nat.le_total u 1074 with h | h
    · rw [Nat.min_eq_right h]; exact hhi
    · rw [Nat.min_eq_left h]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hhi
  · have hmax : Max.max (-1074 : Int) (E - 52) = -((Min.min 1074 u : Nat) : Int) := by omega
    have hsc : scaleFraction N Dd (-Max.max (-1074 : Int) (E - 52)) = (N * 2^(Min.min 1074 u), Dd) := by
      rw [hmax, Int.neg_neg]
      simp only [scaleFraction, show ¬ (((Min.min 1074 u : Nat) : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    rw [hsc, show (Max.max (-1074 : Int) (E - 52) + 1074).toNat = 1074 - Min.min 1074 u by omega]
    congr 1
    have hq := roundQuotient_le_succ (N * 2^(Min.min 1074 u)) Dd
    have hb : N * 2^(Min.min 1074 u) < 2^53 * Dd := by
      rcases Nat.le_total u 1074 with h | h
      · rw [Nat.min_eq_right h]; exact hhi
      · rw [Nat.min_eq_left h]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hhi
    have hdiv : N * 2^(Min.min 1074 u) / Dd < 2^53 := div_lt_of_lt_mul' hb
    dsimp only
    generalize N * 2^(Min.min 1074 u) / Dd = d0 at hq hdiv
    generalize roundQuotient (N * 2^(Min.min 1074 u)) Dd = q at hq ⊢
    generalize Min.min 1074 u = t
    omega

end JS.Number
