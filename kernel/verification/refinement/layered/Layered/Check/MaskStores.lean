import Layered.Check.PackageContext
import Layered.Check.PackageVerdicts

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A mask resets the active checking store's values and retains each pooled store. -/
theorem mask_reset_fields {i out : parse.Input}
    (h : parse.transaction.Input.clear_checking_stores_for_mask i = Result.ok out) :
    out = { i with checks := out.checks, context_reset := true } ∧
    out.package_verdicts.2 = i.package_verdicts.2 ∧ out.package_verdicts.1 = i.package_verdicts.1 ∧
    (∀ W ev, NativeOK W ⟨out.checks, ev⟩ → StoreInv W Ghost.init out.checks ev) := by
  sorry

/-- Successful capture after an explicit reset advances the counter even when spellings agree. -/
theorem capture_after_reset {i out : parse.Input} {ctx : synthetic.Context}
    (reset : i.context_reset = true) (h : parse.views.Input.context i = Result.ok (ctx, out)) :
    ctx.generation.val = i.generations.val + 1 := by
  sorry

/-- A store tagged before a mask contributes only its keyed receipts to a newly captured job. -/
theorem for_context_after_reset {i out : parse.Input} {ctx : synthetic.Context} {s selected : nbe.Store}
    {g : U64} (tag : s.generation = some g) (bound : g.val ≤ i.generations.val)
    (reset : i.context_reset = true) (capture : parse.views.Input.context i = Result.ok (ctx, out))
    (useStore : nbe.Store.for_context s ctx = Result.ok selected) :
    ∃ fresh k, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok fresh ∧
      synthetic.Context.impl.known ctx = Result.ok k ∧
      selected = { fresh with native := selected.native, verdict_known := k, generation := some ctx.generation } ∧
      (s.verdict_known = k → selected.native = s.native) ∧
      (s.verdict_known ≠ k → std.collections.hash.map.HashMap.clear s.native = Result.ok selected.native) := by
  sorry

end Layered.Check
