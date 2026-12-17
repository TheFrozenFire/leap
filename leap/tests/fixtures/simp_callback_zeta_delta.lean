import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A Lean simproc that `simp` calls back (Mathlib's `field`) runs in the run's `zetaDeltaSet`: its discharger
simplifies the side goal `0 < f 0` with the run's arguments, whose positivity proof states it of the let variable
`g` the run unfolds, and clears the denominators. -/

theorem simpCallbackZetaDelta (f : ℕ → ℝ) (k a : ℝ) (hk : 0 < k) (hf : 1 < f 0)
    (h : a * f 0 ≤ k * (√(f 0) / √k * (√(f 0) / √k))) : a ≤ 1 := by
  let g := f 0
  change a * g ≤ k * (√g / √k * (√g / √k)) at h
  simp [g, field, (lt_trans one_pos hf : 0 < g), hk, le_of_lt] at h
  exact h
