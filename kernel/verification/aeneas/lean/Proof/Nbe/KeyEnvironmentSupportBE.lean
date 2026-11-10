import Proof.Nbe.KeyEnvironmentPrimitiveBE
import Proof.Nbe.KeyEnvPrefixBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Successful key normalization keeps only source captures, including cache
hits and frame reuse. The result retains the same ghost as the evaluator post. -/
theorem keyEnv_execution_restricts {W G Δ names self env σ e out}
    (invariant : Inv W G Δ names self)
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (call : nbe.Engine.key_env self env e = ok out) :
    EnginePost W names G Δ self out (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ τ.Restricts σ ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
  have expanded := call
  unfold nbe.Engine.key_env at expanded
  obtain ⟨view, viewed, expanded⟩ := bind_eq_ok expanded
  obtain ⟨loose, looseRead, expanded⟩ := bind_eq_ok expanded
  by_cases closed : loose = 0#u64
  · subst loose
    simp only [ite_true] at expanded
    obtain ⟨root, rootCall, expanded⟩ := bind_eq_ok expanded
    cases Result.ok_injective expanded
    obtain ⟨rootRead, origin⟩ := rootOf_inv invariant viewed source rootCall
    refine ⟨G, Δ, .refl _ _, .refl _, invariant, .refl _, fun key success => ?_⟩
    cases success
    refine ⟨.mk σ.subst [], rootRead, ⟨rfl, ?_⟩, ?_, rfl, ?_⟩
    · intro i value captured
      simp [CEnv.cell, CEnv.cells] at captured
    · rw [origin]
      exact .independent _
    · intro i mentioned
      exact ((invariant.avoids_of_loose_zero viewed looseRead i).not_mentions mentioned).elim
  · obtain ⟨_, effects⟩ := key_env_nonclosed_effects source viewed looseRead closed call
    obtain ⟨G', Δ', ghost, frame, finalInvariant, growth, post⟩ :=
      NeedsBE.keyEnv_spec W names self env e out call G Δ σ invariant source below usable
    refine ⟨G', Δ', ghost, frame, finalInvariant, growth, fun key success => ?_⟩
    obtain ⟨τ, reading, _, origin, agreement⟩ := post key success
    refine ⟨τ, reading, ⟨agreement.1, ?_⟩, origin, agreement⟩
    by_cases root : key = nbe.ROOT
    · subst key
      have same := Reads.functional reading finalInvariant.store.rootEnv
      subst τ
      intro i value captured
      simp [CEnv.cell, CEnv.cells] at captured
    · rcases effects key success with same | ⟨node, indexed, memo⟩
      · subst key
        have same := Reads.functional reading (source.mono growth)
        subst τ
        exact fun _ _ captured => captured
      · obtain ⟨source', target, sourceRead, targetRead, assignment, cells, _⟩ :=
          finalInvariant.cache.pruned env node indexed (by simpa only [memo] using root)
        cases Reads.functional sourceRead (source.mono growth)
        rw [memo] at targetRead
        cases Reads.functional targetRead reading
        exact (restricts_of_mask assignment cells).2

end Kernel.Proof.Nbe
