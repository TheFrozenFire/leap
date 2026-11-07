import JS.Verify.Lib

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
