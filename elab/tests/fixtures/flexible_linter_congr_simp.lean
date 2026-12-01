import Mathlib.Tactic.Linter.FlexibleLinter

/-! The flexible linter re-runs `simp` on a goal it reports (`generateSimpSuggestion`, in the tactic's saved
`ContextInfo`, after the command), and that `simp` realizes `g.congr_simp`, which the proof's own `simp` did not: the
module exports it as stock does, a theorem (`MathFin.Models.Rates.VasicekMarket`'s `congr_simp`). -/

set_option linter.flexible true

def g (n : Nat) (_h : n ≠ 0) : Nat := n

theorem t (a : Nat) (ha : a + 0 ≠ 0) : g (a + 0) ha = a ∧ True := by
  simp [-Nat.add_zero]
  exact rfl
