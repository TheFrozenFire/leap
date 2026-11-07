import JS.Number.Nat

namespace TheAlgorithms.Lib

/-- A match uses JavaScript equality: signed zeros match, and NaNs do not. -/
def Matches (xs : Array JS.Number) (target : JS.Number) (i : Nat) : Prop :=
  ∃ h : i < xs.size, JS.Number.equal xs[i] target = true

/-- The first matching index, with every earlier index excluded. -/
def FirstMatch (xs : Array JS.Number) (target : JS.Number) (i : Nat) : Prop :=
  Matches xs target i ∧ ∀ j, j < i → ¬ Matches xs target j

/-- A first matching index is unique even when the input contains duplicates. -/
theorem firstMatch_unique {xs : Array JS.Number} {target : JS.Number} {i j : Nat}
    (hi : FirstMatch xs target i) (hj : FirstMatch xs target j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (hj.2 i h hi.1)
  · exact h
  · exact False.elim (hi.2 j h hj.1)

end TheAlgorithms.Lib

namespace JS.Number

/-- The numeric not-found sentinel is distinct from every safe natural index. -/
theorem ofNat_ne_neg_one {i : Nat} (hi : i ≤ 2^53) : ofNat i ≠ ofInt (-1) := by
  intro h
  have hr := toRat?_ofNat hi
  rw [h, toRat?_ofInt (-1) (by decide)] at hr
  have he := Option.some.inj hr
  have : (0 : Rat) ≤ (i : Rat) := by exact_mod_cast (Nat.zero_le i)
  simp only [Rat.intCast_neg, Rat.intCast_one] at he
  rw [← he] at this
  contradiction

/-- Subtracting one from numeric zero gives the search sentinel exactly. -/
theorem zero_sub_one : sub (ofNat 0) (ofNat 1) = ofInt (-1) := by
  exact sub_ofInt 0 1 (by decide) (by decide) (by decide)

end JS.Number
