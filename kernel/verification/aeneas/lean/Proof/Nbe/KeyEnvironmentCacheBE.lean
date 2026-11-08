import Proof.Nbe.KeyEnvironmentBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

/-- Exact pruning memos preserve every scope bound and the source term's observed cells. -/
theorem keyEnv_memo {W names self env e G Δ σ view node}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hv : nbe.Engine.view self = ok view)
    (hn : self.s.envs.val[env.val]? = some node)
    (hm : nbe.View.mask view e = ok node.pruned_mask)
    (hmask : node.pruned_mask ≠ scope_backend.ALL_VARIABLES) (hp : node.pruned ≠ nbe.ROOT) :
    EnginePost W names G Δ self (.Ok node.pruned, self) (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ (∀ k, σ.Below k → τ.Below k) ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
  obtain ⟨source, target, hsource, htarget, hsubst, hcells, horigin⟩ := hi.cache.pruned env node hn hp
  cases (Reads.functional hsource he)
  have restricts := restricts_of_mask hsubst hcells
  refine ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun key hk => ?_⟩
  cases hk
  exact ⟨target, htarget, fun _ hb => restricts.below hb, horigin,
    hi.agree_of_mask hv hm hmask hsubst (fun i hi => by rw [hcells]; simp [hi])⟩

/-- Exact pruning memos drop only source captures and leave every local and prefix certificate intact. -/
theorem keyEnv_memo_prefix {W names self env G Δ σ node}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hn : self.s.envs.val[env.val]? = some node) (hp : node.pruned ≠ nbe.ROOT)
    (n) (hσ : σ.LocalPrefix W n) :
    LocalFootprint n self self ∧ StorePrefixInv W (Rd.ofEngine names self) ∧
      PrefixEnvReads W n (Rd.ofEngine names self) node.pruned := by
  obtain ⟨source, target, hsource, htarget, hsubst, hcells, horigin⟩ := hi.cache.pruned env node hn hp
  cases (Reads.functional hsource he)
  exact ⟨.refl _ _, hi.prefixes, target, htarget,
    (restricts_of_mask hsubst hcells).localPrefix hσ⟩

end Kernel.Proof.Nbe
