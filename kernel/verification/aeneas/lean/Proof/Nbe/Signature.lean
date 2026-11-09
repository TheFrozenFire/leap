import Proof.Nbe.SignatureSupport
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Signature lookup and construction preserve the invariant and certify
 every argument skipped by a returned mask. The absence scanner supplies its
 declaration certificate independently of the evaluator fixed point. -/
theorem signature_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hAbsent : NeedsBC.AbsentArgumentsSpec W names) :
    Contract.signature W names (Proof.Core.body fs) := by
  intro self n out h G Δ hinv
  dsimp only [Proof.Core.signature, Proof.Core.body] at h
  obtain ⟨hit, hh, h⟩ := bind_eq_ok h
  have hlookup : Model.FiniteMap.lookup self.s.signatures.contents n = hit := by
    simpa only [std.collections.hash.map.HashMap.get,
      show core.borrow.Borrow.Blanket Std.U32 = ⟨fun k => ok k⟩ from rfl,
      Model.search_identity _ Terms.u32_eq_spec, bind_ok, Model.FiniteMap.lookup,
      Result.ok.injEq] using hh
  cases hit with
  | some sig =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv => by cases hv; exact fun i hi => hinv.cache.signatures n sig i hlookup hi⟩
  | none =>
    simp only [core.option.Option.take] at h
    obtain ⟨⟨r, self1⟩, hd, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ :=
      ih.declared_signature _ n _ hd G Δ (hinv.probeControls none self.exhausted)
    obtain ⟨sig, hsig, h⟩ := bind_eq_ok h
    have hsArgs : ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
        Evidence W G1.locals .independent (.sigArg n i) := by
      cases r with
      | Ok val =>
        simp only [core.result.Result.unwrap_or_default] at hsig
        cases Result.ok_injective hsig
        exact hq1 _ rfl
      | Err err =>
        simp only [core.result.Result.unwrap_or_default,
          nbe.Signature.Insts.CoreDefaultDefault.default] at hsig
        cases Result.ok_injective hsig
        intro i hi hb
        change (0 : Nat).testBit i = true at hb
        simp at hb
    obtain ⟨⟨mask, self2⟩, ha, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ := hAbsent self1 n mask self2 ha G1 Δ1 hi1
    have hsAbsent := hq2 mask rfl
    obtain ⟨⟨old, sigs⟩, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hc := Terms.map_insert_contents Terms.u32_eq_spec hins
    have hcert : ∀ k (sig' : nbe.Signature) i,
        Model.FiniteMap.lookup sigs.contents k = some sig' → i < 64 →
          (sig'.argument_props.val.testBit i = true →
            Evidence W G2.locals .independent (.sigArg k i)) ∧
          (sig'.absent.val.testBit i = true → AbsentArg W k i) := by
      intro k sig' i hk hi
      rw [hc] at hk
      by_cases he : k = n
      · subst k
        simp only [Model.FiniteMap.lookup_put_same, Option.some.injEq] at hk
        subst sig'
        exact ⟨fun hb => (hsArgs i hi hb).grow hg2.locals, hsAbsent i hi⟩
      · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at hk
        exact hi2.cache.signatures k sig' i hk hi
    refine ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2,
      (hi2.withSignatures sigs hcert).probeControls self.probe self.exhausted,
      (hx1.trans hx2).trans (StoreExtends.signatures _ sigs).issued, ?_⟩
    intro result hr
    cases hr
    exact fun i hi => ⟨fun hb => (hsArgs i hi hb).grow hg2.locals, hsAbsent i hi⟩

end Kernel.Proof.Nbe
