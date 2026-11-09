import Proof.Nbe.Under

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Telescope callbacks instantiate the captured type at the caller's fresh rigid level. -/
theorem under_telescope_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : NeedsBC.TelescopeBinderSpec W names fs := by
  intro callback self dom p k out call G Δ P D inv hp hd bp bd up ud
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback p k en x result invoked G1 Δ1 P (.rigidVar Δ.depth D)
    entry.inv hp1 entry.reads bp1 bx up1 ux).map
  intro Δ2 G2 R sig bits i hi bit Δ'' current allowed
  obtain ⟨B, instantiated, tail⟩ := bits i hi bit Δ'' current
    (entry.pairRefines hp up ud Δ'' allowed)
  exact ⟨Δ.depth, B, bp.fresh (Nat.le_refl _), bd.fresh (Nat.le_refl _), instantiated, tail⟩

end Kernel.Proof.Nbe
