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
  unfold parse.transaction.Input.clear_checking_stores_for_mask at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨⟨fresh, _, rfl⟩, inv⟩ := reset_keeping_verdicts_spec hs
  exact ⟨rfl, rfl, rfl, inv⟩

/-- Successful capture after an explicit reset advances the counter even when spellings agree. -/
theorem capture_after_reset {i out : parse.Input} {ctx : synthetic.Context}
    (reset : i.context_reset = true) (h : parse.views.Input.context i = Result.ok (ctx, out)) :
    ctx.generation.val = i.generations.val + 1 := by
  unfold parse.views.Input.context at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases b <;> simp only [reset, Bool.false_eq_true, ↓reduceIte] at hs <;>
    cases Result.ok_injective hs <;>
    simp only [reset, lift, alloc.sync.Arc.new, alloc.sync.Arc.clone, bind_ok, ↓reduceIte] at h <;>
    obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
    obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
    obtain ⟨_, _, h⟩ := bind_eq_ok h <;>
    obtain ⟨_, hg, h⟩ := bind_eq_ok h <;>
    obtain ⟨_, hc, h⟩ := bind_eq_ok h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h) <;>
    unfold synthetic.Context.new at hc <;>
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc <;> cases Result.ok_injective hc <;>
    exact Leap.Refinement.Models.uscalar_checked_add_expect_val hg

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
  have gen := capture_after_reset reset capture
  have ne : g ≠ ctx.generation := by rintro rfl; omega
  obtain ⟨k, base, vs, hk, _, miss, kept, cleared, rfl⟩ := store_for_context_spec useStore
  obtain ⟨fresh, hf, rfl⟩ := miss g tag ne
  exact ⟨fresh, k, hf, hk, rfl, kept, cleared⟩

end Layered.Check
