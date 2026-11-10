import Proof.Nbe.PruneCorrectBE
import Proof.Nbe.KeyEnvironmentCacheBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Pruning's exact cells preserve the source term's observed environment and every scope bound. -/
theorem keyEnv_prune {W G Δ names self env σ mask e view out}
    (hi : Inv W G Δ names self) (source : EnvRep (Rd.ofEngine names self) env σ)
    (usable : (G.handles.env env).Allows Δ)
    (viewed : nbe.Engine.view self = ok view) (masked : nbe.View.mask view e = ok mask)
    (exactMask : mask ≠ scope_backend.ALL_VARIABLES)
    (call : nbe.Engine.prune self env mask = ok out) :
    EnginePost W names G Δ self out (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ (∀ k, σ.Below k → τ.Below k) ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
  obtain ⟨G', Δ', ghost, frame, inv, grow, result⟩ := prune_correct hi source usable call
  refine ⟨G', Δ', ghost, frame, inv, grow, fun key hk => ?_⟩
  obtain ⟨τ, reading, assignment, cells, origin⟩ := result key hk
  exact ⟨τ, reading, fun _ hb => (restricts_of_mask assignment cells).below hb, origin,
    hi.agree_of_mask viewed masked exactMask assignment (fun i bit => by rw [cells]; simp [bit])⟩

/-- Key normalization preserves the exact source observations through closed, identity, memo, allocation and frame-reuse branches. -/
theorem NeedsBE.keyEnv_spec (W : World) (names : verified_arena.Arena env.NameKey) : NeedsBE.KeyEnvSpec W names := by
  intro self env e out call G Δ σ hi source scope usable
  have original := call
  unfold nbe.Engine.key_env at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨loose, hloose, call⟩ := bind_eq_ok call
  split at call
  · rename_i closed
    exact keyEnv_closed hi source viewed (closed ▸ hloose) original
  · obtain ⟨mask, masked, call⟩ := bind_eq_ok call
    obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨node, indexed, call⟩ := bind_eq_ok call
    have raw := vec_index indexed
    rw [U32.cast_Usize_val_eq] at raw
    have identity : EnginePost W names G Δ self (.Ok env, self) (fun _ G' R key =>
        ∃ τ, EnvRep R key τ ∧ (∀ k, σ.Below k → τ.Below k) ∧
          (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
      exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun key hk => by
        cases hk
        exact ⟨σ, source, fun _ h => h, .refl _, rfl, fun _ _ => rfl⟩⟩
    split at call
    · cases Result.ok_injective call; exact identity
    · rename_i exactMask
      split at call
      · cases Result.ok_injective call; exact identity
      · split at call
        · rename_i sameMask
          obtain ⟨different, compared, call⟩ := bind_eq_ok call
          have cmp : different = !decide (node.pruned = nbe.ROOT) := by
            simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              nbe.EnvId.Insts.CoreCmpPartialEqEnvId, nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq,
              lift] using compared.symm
          split at call
          · rename_i isDifferent
            cases Result.ok_injective call
            exact keyEnv_memo hi source viewed raw (sameMask ▸ masked)
              (sameMask.symm ▸ exactMask) (by intro eq; simp [cmp, eq] at isDifferent)
          · exact keyEnv_prune hi source usable viewed masked exactMask call
        · exact keyEnv_prune hi source usable viewed masked exactMask call

end Kernel.Proof.Nbe
