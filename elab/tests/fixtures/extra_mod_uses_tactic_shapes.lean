import Lean
import CompPoly.Bivariate.Bytes

/-! The kernel proof's tactic shapes that stock records `Init.Meta` and `Lean.Meta.Tactic.SplitIf` uses for
(`Proof.Nbe.QuoteSort`, `Proof.Nbe.QuotFootprint`), in a module that imports `Lean` as they do through Aeneas, so
that the tactics' elaborators are in its environment: an imported tactic macro, and `split at h` without
`backward.split`. -/

set_option backward.split false

theorem fixtureReduce (n : Nat) (h : (if false = true then 0 else n + 0) = 1) : n = 1 := by
  fixture_reduce h
  exact h

theorem fixtureSplit (b : Bool) (n m : Nat) (h : (if b then n else m) = 1) : n = 1 ∨ m = 1 := by
  split at h
  · exact .inl h
  · exact .inr h
