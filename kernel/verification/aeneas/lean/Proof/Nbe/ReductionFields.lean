import Proof.Nbe.ReductionMajor

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The fields closure derives instantiation and the proof-only remainder. -/
theorem fields_are_proofs_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.fields_are_proofs_closure_call_once W names (Proof.Core.body fs) := by
  intro P self x out h G Δ a b hinv ha hb hba hbb hua hub
  dsimp only [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once, Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.instantiate self P x _ hi G Δ a b hinv ha hb hba hbb hua hub
  cases r with
  | Err e =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok val =>
    obtain ⟨B, hB, hscB, huB, hatB⟩ := hq1 val rfl
    dsimp! at h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.fields_are_proofs en val out h G1 Δ1 B hinv1 hB
        (by rw [hfg1.depth]; exact hscB _ ⟨hba, hbb⟩)
        (huB _ (hfg1.usable (LocalOrigin.join_allows hua hub)))
    have hatB' := (hatB.grow hg2.locals).frameGrows hfg2
    refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
      fun v hv ht d hd ho hps hss => ?_⟩
    exact ⟨B, hatB' d hd ho hps hss, hq2 v hv ht d hd (huB _ ho) hps hss⟩

end Kernel.Proof.Nbe
