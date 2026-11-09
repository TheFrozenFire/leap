import Proof.Nbe.Under

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Eta comparison callbacks use a rigid variable fresh for the lambda, neutral, function type and domains. -/
theorem under_eta_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : NeedsBC.EtaBinderSpec W names fs := by
  intro callback self dom p q out call G Δ d σ body h es P D E inv hp hq hd bp bq bt bd be up uq ud
  apply under_contract _ _ call inv hd ud (fun _ _ _ _ h => h)
  intro en x G1 Δ1 result entry invoked
  obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
  obtain ⟨hq1, bq1, uq1⟩ := entry.val hq bq uq
  obtain ⟨bx, ux⟩ := entry.argument bd ud
  apply (callback p q en x result invoked G1 Δ1 d σ body (.neutral h es) (.rigidVar Δ.depth D)
    entry.inv hp1 hq1 entry.reads bp1 bq1 bx up1 uq1 ux).map
  intro Δ2 G2 R verdict positive ht
  exact ((positive ht).restrict (entry.tripleRefines hp hq up uq ud)).mono fun _ related => by
    obtain ⟨B, C, TL, TC, ps, sc, evidence⟩ := related
    exact ⟨Δ.depth, B, C, TL, TC, ps, sc, bp.fresh (Nat.le_refl _), bq.fresh (Nat.le_refl _),
      bt.fresh (Nat.le_refl _), bd.fresh (Nat.le_refl _), be.fresh (Nat.le_refl _), evidence⟩

end Kernel.Proof.Nbe
