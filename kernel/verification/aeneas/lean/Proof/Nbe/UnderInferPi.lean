import Proof.Nbe.Under
import Proof.Nbe.NeedsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A Π body callback supplies inference and a sort level under a fresh rigid argument. -/
theorem under_infer_pi_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : UnderInferPiBT W names fs := by
  intro callback self dom env body check out call G Δ D σ inv hd he bd be ud ue hts
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨he1, be1, ue1⟩ := entry.env he be ue
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback check en env body x result invoked G1 Δ1 σ (.rigidVar Δ.depth D)
    entry.inv he1 entry.reads be1 bx ue1 ux
    (by
      have hl : Δ1.termLocals = Δ.termLocals := entry.frame.termLocals
      simpa only [hl] using hts)).map
  intro Δ2 G2 R level evidence
  obtain ⟨u, read, related⟩ := evidence
  refine ⟨u, read, (related.restrict (entry.envRefines he ue ud body)).mono ?_⟩
  intro Δ'' evidence
  obtain ⟨T, inferred, reduced⟩ := evidence
  exact ⟨Δ.depth, T, bd.fresh (Nat.le_refl _), be.fresh (Nat.le_refl _), inferred, reduced⟩

end Kernel.Proof.Nbe
