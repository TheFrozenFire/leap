import JS.Verify

open JS JS.Verify.Lib

-- The public verification import supplies the library and its automation registrations.
example {a b c : Number} (hab : Number.lessThan a b = some true)
    (hbc : Number.lessThan b c = some true) : Number.lessThan a c = some true := by grind

example {a b c : Number} (hab : le a b) (hbc : le b c) : le a c := by grind

example {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : Number.lessThan a b ≠ some true) : Number.lessThan a b = some false := by grind

example {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) : le a b ∨ le b a := by grind

example {a : Number} (h : a.isNaN = true) (b : Number) :
    Number.lessThan a b = none ∧ Number.equal b a = false := by simp [h]

example : Number.equal Number.posZero Number.negZero = true ∧
    Number.lessThan Number.posZero Number.negZero = some false := by simp

example {n : Nat} (hn : n ≤ 2^53) : Number.ofNat n ≠ Number.ofInt (-1) := by simp [ts_simp, hn]

example {n : Nat} (hn : n < 2^53) :
    Number.floor (Number.div (Number.ofNat n) (Number.ofNat 2)) = Number.ofNat (n / 2) := by
  simp [ts_simp, hn]

example {n : Int} (hlo : -2^31 ≤ n) (hhi : n < 2^31) :
    Shallow.isar1 n = some (n / 2) := by simp_all [ts_simp]

example {xs : Array Number} (hn : NoNaN xs) (hi : i < xs.size) (hj : j < xs.size) :
    NoNaN (xs.swap i j hi hj) := by grind

example (xs : Array Number) (hi : i < xs.size) (hj : j < xs.size) (x : Number) :
    (xs.swap i j hi hj).count x = xs.count x := by simp

example (xs : Array Number) (i : Nat) : xs.extract 0 i ++ xs.extract i xs.size = xs := by simp

example {xs : Array Number} (hs : Sorted xs) : Sorted (xs.extract i j) := by grind

example {xs : Array Number} (hi : i + 1 < xs.size)
    (h : Number.lessThan xs[i + 1] xs[i] = some true) :
    inversionCount (xs.swap i (i + 1) (by omega) hi) < inversionCount xs := by grind

example {xs : Array Number} (h : Top xs xs.size) : Sorted xs := by simp_all

example {n : Nat} (h : n ≤ 2^32 - 1) : n < 2^53 := by ts_auto [] []
