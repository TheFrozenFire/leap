import Proof.Nbe.Under
import Proof.Nbe.NeedsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A delayed lambda type's body is checked under a variable fresh for its domain and captures. -/
theorem under_checked_lam_type_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : UnderCheckedLamTypeBT W names fs := by
  intro callback self dom p out call G Δ D σ body inv hd hp bd be ud up
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp ⟨bd, be⟩ up
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback en p x result invoked G1 Δ1 (.lamType D σ body) (.rigidVar Δ.depth D)
    entry.inv hp1 entry.reads bp1 bx up1 ux).map
  intro Δ2 G2 R level evidence
  obtain ⟨u, read, related⟩ := evidence
  refine ⟨u, read, (related.restrict (entry.pairRefines hp up ud)).mono ?_⟩
  intro Δ'' evidence
  obtain ⟨B, instantiated, T, typed, reduced⟩ := evidence
  exact ⟨Δ.depth, B, T, bd.fresh (Nat.le_refl _), be.fresh (Nat.le_refl _), instantiated, typed, reduced⟩

end Kernel.Proof.Nbe
