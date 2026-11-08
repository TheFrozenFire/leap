import Proof.Nbe.PushSelectedValuesBE
import Proof.Nbe.KeyEnvironmentCacheBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A successful mutable vector index writes the replacement at the indexed position. -/
theorem vec_index_mut_written {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (x, back))
    (y : α) : (back y).val[i.val]? = some y := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  have hi := vec_index (by simpa only [alloc.vec.Vec.index_slice_index] using hw)
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨_, rfl⟩ := h'
  simp [alloc.vec.Vec.set_val_eq, (List.getElem?_eq_some_iff.mp hi).1]

/-- Pruning retains local identities and records every successful result in its source node's memo. -/
theorem prune_memo_effects {names self env σ mask out}
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (call : nbe.Engine.prune self env mask = ok out) :
    out.2.s.local_ids = self.s.local_ids ∧
      ∀ key, out.1 = .Ok key → ∃ node,
        out.2.s.envs.val[env.val]? = some node ∧ node.pruned = key := by
  unfold nbe.Engine.prune at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, en⟩, pushed, call⟩ := bind_eq_ok call
  obtain ⟨shape, extension, copied⟩ := push_values_spec source pushed
  have localIds : en.s.local_ids = self.s.local_ids := by
    have same := congrArg nbe.Store.local_ids extension.shape
    exact same
  cases result with
  | Err err =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨localIds, by intro key h; cases h⟩
  | Ok success =>
    iterate 10 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨existing, _, call⟩ := bind_eq_ok call
    cases existing with
    | some f =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨i, cast, call⟩ := bind_eq_ok call
      simp only [lift] at cast
      cases Result.ok_injective cast
      obtain ⟨⟨node, back⟩, indexed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      refine ⟨localIds, fun key hk => ?_⟩
      cases hk
      exact ⟨_, by simpa only [U32.cast_Usize_val_eq] using
        vec_index_mut_written indexed {node with pruned_mask := mask, pruned := f}, rfl⟩
    | none =>
      iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨probe, table⟩, _, call⟩ := bind_eq_ok call
      cases probe with
      | Found v =>
        obtain ⟨i, cast, call⟩ := bind_eq_ok call
        simp only [lift] at cast
        cases Result.ok_injective cast
        obtain ⟨⟨node, back⟩, indexed, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        refine ⟨localIds, fun key hk => ?_⟩
        cases hk
        exact ⟨_, by simpa only [U32.cast_Usize_val_eq] using
          vec_index_mut_written indexed {node with pruned_mask := mask, pruned := _}, rfl⟩
      | Vacant slot =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨i, cast, call⟩ := bind_eq_ok call
        simp only [lift] at cast
        cases Result.ok_injective cast
        obtain ⟨⟨node, back⟩, indexed, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        refine ⟨localIds, fun key hk => ?_⟩
        cases hk
        exact ⟨_, by simpa only [U32.cast_Usize_val_eq] using
          vec_index_mut_written indexed {node with pruned_mask := mask, pruned := _}, rfl⟩

/-- A nonclosed key is unchanged or is recorded as the source environment's exact restriction. -/
theorem key_env_nonclosed_effects {names self env σ term out view loose}
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (viewed : nbe.Engine.view self = ok view)
    (looseRead : nbe.View.loose view term = ok loose) (nonclosed : loose ≠ 0#u64)
    (call : nbe.Engine.key_env self env term = ok out) :
    out.2.s.local_ids = self.s.local_ids ∧
      ∀ key, out.1 = .Ok key → key = env ∨ ∃ node,
        out.2.s.envs.val[env.val]? = some node ∧ node.pruned = key := by
  unfold nbe.Engine.key_env at call
  rw [viewed, bind_ok, looseRead, bind_ok, ite_eq_right nonclosed] at call
  obtain ⟨mask, _, call⟩ := bind_eq_ok call
  obtain ⟨idx, cast, call⟩ := bind_eq_ok call
  simp only [lift] at cast
  cases Result.ok_injective cast
  obtain ⟨node, indexed, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact ⟨rfl, fun key hk => by cases hk; exact .inl rfl⟩
  · split at call
    · cases Result.ok_injective call
      exact ⟨rfl, fun key hk => by cases hk; exact .inl rfl⟩
    · split at call
      · obtain ⟨b, _, call⟩ := bind_eq_ok call
        split at call
        · cases Result.ok_injective call
          exact ⟨rfl, fun key hk => by
            cases hk
            exact .inr ⟨node, by simpa only [U32.cast_Usize_val_eq] using vec_index indexed, rfl⟩⟩
        · obtain ⟨localIds, memo⟩ := prune_memo_effects source call
          exact ⟨localIds, fun key hk => .inr (memo key hk)⟩
      · obtain ⟨localIds, memo⟩ := prune_memo_effects source call
        exact ⟨localIds, fun key hk => .inr (memo key hk)⟩

/-- Exact pruning memos make the prefix guarantee a consequence of the main key-environment contract. -/
theorem keyEnvPrefix_of_keyEnv {W names} (keys : NeedsBE.KeyEnvSpec W names) :
    NeedsBE.KeyEnvPrefixSpec W names := by
  intro self env term out call G Δ σ invariant source below usable n prefixes sourcePrefix
  have expanded := call
  unfold nbe.Engine.key_env at expanded
  obtain ⟨view, viewed, expanded⟩ := bind_eq_ok expanded
  obtain ⟨loose, looseRead, expanded⟩ := bind_eq_ok expanded
  by_cases closed : loose = 0#u64
  · subst loose
    exact keyEnv_closed_prefix invariant source viewed looseRead call n prefixes
  obtain ⟨localIds, effects⟩ := key_env_nonclosed_effects source viewed looseRead closed call
  obtain ⟨G', Δ', ghost, frame, finalInvariant, growth, post⟩ :=
    keys self env term out call G Δ σ invariant source below usable
  refine ⟨?_, finalInvariant.prefixes, ?_⟩
  · intro c i ty value hi
    rw [localIds]
  · intro key success
    by_cases root : key = nbe.ROOT
    · subst key
      exact ⟨.mk id [], finalInvariant.store.rootEnv, trivial⟩
    rcases effects key success with same | ⟨node, indexed, memo⟩
    · subst key
      exact ⟨σ, source.mono growth, sourcePrefix⟩
    · obtain ⟨source', target, sourceRead, targetRead, subst, cells, origin⟩ :=
        finalInvariant.cache.pruned env node indexed (by simpa only [memo] using root)
      cases Reads.functional sourceRead (source.mono growth)
      rw [memo] at targetRead
      exact ⟨target, targetRead, (restricts_of_mask subst cells).localPrefix sourcePrefix⟩

end Kernel.Proof.Nbe
