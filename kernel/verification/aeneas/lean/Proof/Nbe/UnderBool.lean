import Proof.Nbe.Under
import Proof.Nbe.NeedsBR

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Boolean binder callbacks run at the caller's fresh rigid level and preserve the outer invariant. -/
theorem under_bool_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBR.UnderBoolSpec W names := by
  intro fn rel callback self dom p out call G Δ P D inv hp hd bp bd up ud
  apply under_contract fn _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback p en x result invoked G1 Δ1 P (.rigidVar Δ.depth D)
    entry.inv hp1 entry.reads bp1 bx up1 ux).map
  intro Δ2 G2 R verdict positive ht
  exact ((positive ht).restrict (entry.pairRefines hp up ud)).mono fun _ related =>
    ⟨Δ.depth, bp.fresh (Nat.le_refl _), bd.fresh (Nat.le_refl _), related⟩

end Kernel.Proof.Nbe
