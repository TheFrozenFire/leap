import Proof.Terms.FreeEffects
import Proof.Terms.Rewind

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Fresh storage has no stored free-local handles. -/
theorem free_names_default {s}
    (h : scope_backend.Storage.Insts.CoreDefaultDefault.default = ok s) : FreeNamesWF s := by
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨Levels.arena_default_wf hn, ?_⟩
  intro var index hi
  simp [Kernel.Proof.Levels.arena_default_empty hn] at hi

/-- Initial term storage has a complete free-name table. -/
theorem terms_default_free_names {t}
    (h : term.Terms.Insts.CoreDefaultDefault.default = ok t) : FreeNamesWF t.scope := by
  unfold term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact free_names_default hs

private theorem clone_cache_entries (xs : List (U128 × U32)) :
    Model.cloneEntries core.clone.CloneU128 core.clone.CloneU32 xs = ok xs := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨key, value⟩
    simp [Model.cloneEntries, core.clone.CloneU128, core.clone.CloneU32, ih]

/-- Forking the primitive cache preserves its complete lookup contents. -/
theorem cache_fork_get {cache cache'} (h : verified_cache.Cache.fork cache = ok cache') (key) :
    verified_cache.Cache.get cache' key = verified_cache.Cache.get cache key := by
  unfold verified_cache.Cache.fork at h
  obtain ⟨map, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone at hm
  rw [clone_cache_entries] at hm
  simp only [bind_ok, Model.clonedContents, cache.data.contents.unique, ↓reduceDIte] at hm
  split at hm
  · cases Result.ok_injective hm
    rcases key with ⟨a, b, c⟩
    simp [verified_cache.Cache.get, scope_pack_spec, map_get_lookup u128_eq_spec]
  · simp at hm

/-- Forking retains each free-local representative, including table entries beyond the committed prefix. -/
theorem FreeNamesWF.fork {s s'} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.fork s = ok s') : FreeNamesWF s' := by
  have representation := storage_fork_node_wf hw.storage h
  have hn := (storage_fork_spec h).1
  unfold scope_backend.Storage.fork at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨cache, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨representation, ?_⟩
  intro var index hi
  rw [cache_fork_get hc]
  exact hw var index (by simpa only [hn] using hi)

/-- Commit changes storage layout without changing free-local representatives. -/
theorem FreeNamesWF.freeze {s s' flag} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.freeze s = ok (flag, s')) : FreeNamesWF s' := by
  have representation := storage_freeze_node_wf hw.storage h
  have hn := (storage_freeze_spec h).1
  apply hw.frame representation ?_ (fun _ _ hi => by simpa only [hn] using hi)
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨flag, _⟩, _, h⟩ := bind_eq_ok h
  cases flag with
  | false => cases Result.ok_injective h; rfl
  | true =>
    obtain ⟨⟨flag, _⟩, _, h⟩ := bind_eq_ok h
    cases flag with
    | false => cases Result.ok_injective h; rfl
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl

private theorem rewind_loop_names (length : Usize) : ∀ removed s s',
    scope_backend.Storage.rewind_loop removed s length = ok s' → s'.free_names = s.free_names := by
  partial_induct scope_backend.Storage.rewind_loop
  intro rec ih removed s s' h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some node =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨kept, _, h⟩ := bind_eq_ok h
    cases kept with
    | none =>
      obtain ⟨⟨_, hints⟩, _, h⟩ := bind_eq_ok h
      exact ih rest {s with hints := hints} s' h
    | some bucket =>
      obtain ⟨hints, _, h⟩ := bind_eq_ok h
      exact ih rest {s with hints := hints} s' h

/-- Rewind retains the local-id table; lookups for reclaimed handles are validated before reuse. -/
theorem rewind_free_names {s s' length}
    (h : scope_backend.Storage.rewind s length = ok (true, s')) : s'.free_names = s.free_names := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, _⟩, _, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, _⟩, _, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hh := rewind_loop_names length _ _ _ ho
        exact hh
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, _⟩, _, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, _⟩, _, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨_, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        rfl

/-- Every surviving free local remains the recorded representative after rewind. -/
theorem FreeNamesWF.rewind {s s' length} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) : FreeNamesWF s' := by
  apply hw.frame (storage_rewind_node_wf hw.storage h) (rewind_free_names h)
  intro var index hi
  rw [storage_rewind_node_spec hw.storage h] at hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hbound : index.val < length.val := by
    simp only [List.length_take] at hlt
    omega
  rwa [List.getElem?_take_of_lt hbound] at hi

end Kernel.Proof.Terms
