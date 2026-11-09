import Proof.Nbe.Under
import Proof.Nbe.NeedsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Type-level binder entry retains the instantiated codomain's level at a fresh rigid variable. -/
theorem under_type_level_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : UnderTypeLevelBT W names fs := by
  intro callback self dom p out call G Δ D P inv hd hp bd bp ud up
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback en p x result invoked G1 Δ1 P (.rigidVar Δ.depth D)
    entry.inv hp1 entry.reads bp1 bx up1 ux).map
  intro Δ2 G2 R level evidence
  obtain ⟨u, read, related⟩ := evidence
  refine ⟨u, read, (related.restrict (entry.pairRefines hp up ud)).mono ?_⟩
  intro Δ'' body
  obtain ⟨B, instantiated, typed⟩ := body
  exact ⟨Δ.depth, B, bp.fresh (Nat.le_refl _), bd.fresh (Nat.le_refl _), instantiated, typed⟩

end Kernel.Proof.Nbe
