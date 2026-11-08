import JS.Verify
import JS.Verify.Lib

/-!
# `calculateMean`

The mean of a nonempty array is the sum of its elements by `reduce`, divided by the length. The postcondition states it with the contract's `reduce`, Lean's `Array.foldl`; `reduceI_eq` turns the model's `reduce`, whose callback ignores the index, into it.
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/calculate_mean.ts"

open JS.Shallow

theorem calculateMean.ensures_1 := by
  intro r hr
  unfold calculateMean at hr; simp only [ts_model, calculateMean.body] at *
  ts_exec []
  rw [reduceI_eq]
  rfl

end TheAlgorithms
