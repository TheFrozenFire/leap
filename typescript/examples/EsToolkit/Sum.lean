import JS.Verify
import JS.Verify.Lib

/-!
# `sum`

`verify_ts` generates the model of es-toolkit's `sum`, its link to the reference semantics, and the obligations of its contract: the sum of an empty array is `0`, which the loop's invariant carries.
-/

namespace EsToolkit

verify_ts "../estoolkit/sum.ts"

/-- The integer `0` the loop starts from is the literal `0` of the contract. -/
theorem zero_equal : JS.Number.equal (JS.Number.ofInt 0) (JS.Number.ofNat 0) = true := by
  set_option exponentiation.threshold 2048 in decide

theorem sum.loop_1.init := by
  intro s hs
  simp only [sum.loop_1.entry, sum.loop_1.frame, sum.loop_1.invariant, ts_model] at *
  ts_exec []
  all_goals ts_auto [zero_equal] []

end EsToolkit
