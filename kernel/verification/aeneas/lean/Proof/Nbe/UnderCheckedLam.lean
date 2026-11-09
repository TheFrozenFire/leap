import Proof.Nbe.Under
import Proof.Nbe.NeedsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A lambda body callback supplies full inference under a variable fresh for its domain and captures. -/
theorem under_checked_lam_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : UnderCheckedLamBT W names fs := by
  intro callback self dom env body out call G Δ D σ inv hd he bd be ud ue hts
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨he1, be1, ue1⟩ := entry.env he be ue
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback en env body x result invoked G1 Δ1 σ (.rigidVar Δ.depth D)
    entry.inv he1 entry.reads be1 bx ue1 ux
    (by
      have hl : Δ1.termLocals = Δ.termLocals := entry.frame.termLocals
      simpa only [hl] using hts)).map
  intro Δ2 G2 R value evidence
  obtain ⟨T, _, _, _, inferred⟩ := evidence
  exact (inferred.restrict (entry.envRefines he ue ud body)).mono fun _ typed =>
    ⟨Δ.depth, T, bd.fresh (Nat.le_refl _), be.fresh (Nat.le_refl _), typed⟩

end Kernel.Proof.Nbe
