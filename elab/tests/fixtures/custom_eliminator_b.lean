/-- A `cases` eliminator for `Nat` whose alternatives are `zeroB` and `succB`. -/
@[cases_eliminator]
def natCasesB {motive : Nat → Sort u} (zeroB : motive 0) (succB : ∀ n, motive (n + 1)) : (t : Nat) → motive t
  | 0 => zeroB
  | n + 1 => succB n
