import Layered.Check.Transaction
import Layered.Check.FlushFrames

/-! # Successful flushes with no queued jobs or saved batch -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem settle_without_batch {iter : alloc.vec.into_iter.IntoIter parse.Dispatched}
    {t stores release seen earliest panic1 out}
    (run : parse.Input.settle_batch_loop iter t release stores none seen earliest panic1 = Result.ok out) :
    iter.val = [] ∧ out = (t, release, stores, seen, earliest, panic1) := by
  sorry

/-- A successful finish without a saved batch had no handles to join. -/
theorem finish_without_batch_eq
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (batch : a.pending_batch = none) (run : a.finish = Result.ok (.Ok (), b)) :
    a.pending.val = [] ∧ b = a := by
  sorry

/-- A flush with no queued jobs and no saved batch returns its input, including its store pool. -/
theorem flush_empty_eq
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (jobs : a.jobs.val = []) (batch : a.pending_batch = none)
    (run : a.flush = Result.ok (.Ok (), b)) : b = a := by
  sorry

end Layered.Check
