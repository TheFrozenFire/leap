import Proof.Nbe.PruningMemoBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Writing a pruning memo preserves all represented immutable store contents. -/
theorem setPruned_extends (R : Rd) {env : nbe.EnvId} {node : nbe.EnvNode}
    (source : R.s.envs.val[env.val]? = some node) (mask : U64) (target : nbe.EnvId) :
    StoreExtends R ⟨R.names, {R.s with envs := (R.s.envs.set (UScalar.cast .Usize env)
      {node with pruned_mask := mask, pruned := target})}, R.environment⟩ := by
  exact ⟨.refl _, .refl _, fun _ _ h => h,
    fun e n hn => (envAt_setPruned R source mask target e).symm ▸ hn,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Mutable environment indexing returns its occupied node and exact replacement function. -/
theorem env_index_mut {envs : alloc.vec.Vec nbe.EnvNode} {env : nbe.EnvId} {node back}
    (call : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      envs (UScalar.cast .Usize env) = ok (node, back)) :
    envs.val[env.val]? = some node ∧ ∀ x, back x = envs.set (UScalar.cast .Usize env) x := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at call
  obtain ⟨w, hw, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have hx := vec_index (by simpa only [alloc.vec.Vec.index_slice_index] using hw)
  rw [U32.cast_Usize_val_eq] at hx
  exact ⟨hx, fun _ => rfl⟩

/-- Recording a proved restriction completes the pruning postcondition. -/
theorem prune_finish {W names G G' Δ self en env σ target τ mask node back}
    (hi : Inv W G' Δ names en)
    (growth : EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names en))
    (ghost : GhostExtends G G' (Rd.ofEngine names self))
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (result : EnvRep (Rd.ofEngine names en) target τ)
    (assignment : τ.subst = σ.subst)
    (cells : ∀ i, τ.cell i = if mask.val.testBit i then σ.cell i else none)
    (origin : (G'.handles.env target).Refines (G.handles.env env))
    (indexed : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      en.s.envs (UScalar.cast .Usize env) = ok (node, back)) :
    EnginePost W names G Δ self (.Ok target,
      {en with s := {en.s with envs := back {node with pruned_mask := mask, pruned := target}}})
      (fun _ G'' R key => ∃ τ, EnvRep R key τ ∧ τ.subst = σ.subst ∧
        (∀ i, τ.cell i = if mask.val.testBit i then σ.cell i else none) ∧
          (G''.handles.env key).Refines (G.handles.env env)) := by
  obtain ⟨raw, write⟩ := env_index_mut indexed
  rw [write]
  have origin' : (G'.handles.env target).Refines (G'.handles.env env) := by
    obtain ⟨core, hcore⟩ := Option.isSome_iff_exists.mp source.isSome
    rw [ghost.envs env core hcore]
    exact origin
  have hi' := hi.setPruned raw (source.mono growth) result assignment cells origin'
  have grow := setPruned_extends (Rd.ofEngine names en) raw mask target
  exact ⟨G', Δ, ghost, .refl _, hi', growth.trans grow.issued, fun key hk => by
    cases hk
    exact ⟨τ, result.mono grow, assignment, cells, origin⟩⟩

end Kernel.Proof.Nbe
