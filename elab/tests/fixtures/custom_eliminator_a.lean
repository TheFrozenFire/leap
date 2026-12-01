/-- A `cases` eliminator for `Nat` whose alternatives are `zeroA` and `succA`. -/
@[cases_eliminator]
def natCasesA {motive : Nat → Sort u} (zeroA : motive 0) (succA : ∀ n, motive (n + 1)) : (t : Nat) → motive t
  | 0 => zeroA
  | n + 1 => succA n
