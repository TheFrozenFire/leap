import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The telescope continuation instantiates its binder and advances the
 absolute argument index, preserving the invariant also on an error. -/
theorem telescope_signature_closure_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.telescope_signature_closure_call_once W names (Proof.Core.body fs) := by
  intro p k self x out h G Δ P a hi hp hx hbP hba hup hux
  dsimp only [Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once, Proof.Core.body] at h
  obtain ⟨⟨r, en1⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.instantiate self p x _ hc G Δ P a hi hp hx hbP hba hup hux
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok t =>
    obtain ⟨B, ht, hsc, hu, hat⟩ := hq1 t rfl
    obtain ⟨k1, hk, h⟩ := bind_eq_ok h
    have hkval : k1.val = k.val + 1 := by
      have he := UScalar.add_equiv k 1#u32
      rw [hk] at he
      simpa using he.2.1
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.telescope_signature en1 t k1 out h G1 Δ1 B hi1 ht
        (by rw [hf1.depth]; exact hsc Δ.depth ⟨hbP, hba⟩)
        (hu Δ1 (hf1.allows (LocalOrigin.join_allows hup hux)))
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, ?_⟩
    intro sig hr i hlt hbit Δ'' hcur ho
    have hinst := (hat.evidence trivial).grow hg2.locals
    have htele := (hq2 sig hr i hlt hbit).restrict hu
    refine ⟨B, hinst Δ'' hcur ho, ?_⟩
    simpa only [hkval] using htele Δ'' hcur ho

end Kernel.Proof.Nbe
