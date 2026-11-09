import Proof.Terms.Storage
import Proof.Terms.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Removing interner hints does not change node or metadata storage. -/
theorem storage_rewind_loop_spec (length : Usize) :
    ∀ removed s s', scope_backend.Storage.rewind_loop removed s length = ok s' →
      s'.nodes = s.nodes ∧ s'.meta = s.meta := by
  partial_induct scope_backend.Storage.rewind_loop
  intro f ih removed s s' h
  dsimp only at h
  obtain ⟨⟨o, rest⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  | some node =>
    obtain ⟨hash, _, h⟩ := bind_eq_ok h
    obtain ⟨bucket, _, h⟩ := bind_eq_ok h
    obtain ⟨kept, _, h⟩ := bind_eq_ok h
    cases kept with
    | none =>
      obtain ⟨⟨_, hints⟩, _, h⟩ := bind_eq_ok h
      exact ih rest {s with hints := hints} s' h
    | some bucket =>
      obtain ⟨hints, _, h⟩ := bind_eq_ok h
      exact ih rest {s with hints := hints} s' h

/-- A successful scope rewind retains exactly the requested prefix in both arenas. -/
theorem storage_rewind_node_spec {s s' length}
    (hnw : ArenaWF s.nodes)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) :
    arenaData s'.nodes = (arenaData s.nodes).take length.val := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, _, h⟩ := bind_eq_ok h
  obtain ⟨c1, _, h⟩ := bind_eq_ok h
  obtain ⟨c2, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, nodes⟩, hn, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, metadata⟩, hm, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨he, he'⟩ := storage_rewind_loop_spec length _ _ _ ho
        rw [he]
        exact arena_drain_from hn hnw.base
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, nodes⟩, hn, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, metadata⟩, hm, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨hints, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact arena_truncate hn hnw.base

theorem storage_rewind_spec {s s' length}
    (hnw : ArenaWF s.nodes) (hmw : ArenaWF s.meta)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) :
    arenaData s'.nodes = (arenaData s.nodes).take length.val ∧
      arenaData s'.meta = (arenaData s.meta).take length.val := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, _, h⟩ := bind_eq_ok h
  obtain ⟨c1, _, h⟩ := bind_eq_ok h
  obtain ⟨c2, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, nodes⟩, hn, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, metadata⟩, hm, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨he, he'⟩ := storage_rewind_loop_spec length _ _ _ ho
        rw [he, he']
        exact ⟨by simpa using arena_drain_from hn hnw.base, by simpa using arena_truncate hm hmw.base⟩
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, nodes⟩, hn, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, metadata⟩, hm, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨hints, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact ⟨by simpa using arena_truncate hn hnw.base, by simpa using arena_truncate hm hmw.base⟩

/-- Scope rewind preserves both physical arena invariants. -/
theorem storage_rewind_node_wf {s s' length}
    (hnw : ArenaWF s.nodes)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) :
    ArenaWF s'.nodes := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, _, h⟩ := bind_eq_ok h
  obtain ⟨c1, _, h⟩ := bind_eq_ok h
  obtain ⟨c2, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, nodes⟩, hn, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, metadata⟩, hm, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨he, he'⟩ := storage_rewind_loop_spec length _ _ _ ho
        rw [he]
        exact arena_drain_from_wf hnw hn
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, nodes⟩, hn, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, metadata⟩, hm, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨hints, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact arena_truncate_wf hnw hn

/-- A successful universe rewind retains exactly the requested prefix. -/
theorem storage_rewind_wf {s s' length}
    (hnw : ArenaWF s.nodes) (hmw : ArenaWF s.meta)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) :
    ArenaWF s'.nodes ∧ ArenaWF s'.meta := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c, _, h⟩ := bind_eq_ok h
  obtain ⟨c1, _, h⟩ := bind_eq_ok h
  obtain ⟨c2, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, nodes⟩, hn, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, metadata⟩, hm, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨he, he'⟩ := storage_rewind_loop_spec length _ _ _ ho
        rw [he, he']
        exact ⟨by simpa using arena_drain_from_wf hnw hn, by simpa using arena_truncate_wf hmw hm⟩
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, nodes⟩, hn, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, metadata⟩, hm, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨hints, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact ⟨by simpa using arena_truncate_wf hnw hn, by simpa using arena_truncate_wf hmw hm⟩

/-- A successful universe rewind retains exactly the requested prefix. -/
theorem universes_rewind_spec {u u' length}
    (hw : ArenaWF u.levels)
    (h : term.Universes.rewind u length = ok u') :
    arenaData u'.levels = (arenaData u.levels).take length.val := by
  unfold term.Universes.rewind at h
  obtain ⟨⟨answer, levels, hints⟩, hu, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold verified_level_store.rewind at hu
    obtain ⟨⟨removed, source⟩, hd, hu⟩ := bind_eq_ok hu
    cases removed with
    | none => simp at hu
    | some removed =>
      obtain ⟨hints, _, hu⟩ := bind_eq_ok hu
      cases Result.ok_injective hu
      simpa using arena_drain_from hd hw.base

/-- Universe rewind preserves physical arena validity. -/
theorem universes_rewind_wf {u u' length}
    (hw : ArenaWF u.levels)
    (h : term.Universes.rewind u length = ok u') :
    ArenaWF u'.levels := by
  unfold term.Universes.rewind at h
  obtain ⟨⟨answer, levels, hints⟩, hu, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold verified_level_store.rewind at hu
    obtain ⟨⟨removed, source⟩, hd, hu⟩ := bind_eq_ok hu
    cases removed with
    | none => simp at hu
    | some removed =>
      obtain ⟨hints, _, hu⟩ := bind_eq_ok hu
      cases Result.ok_injective hu
      simpa using arena_drain_from_wf hw hd

/-- The public rewind wrapper truncates syntax, metadata, and universes at its checkpoint. -/
theorem terms_rewind_node_spec {t t' nodes levels}
    (hnw : ArenaWF t.scope.nodes)
    (h : term.Terms.rewind t (nodes, levels) = ok t') :
    arenaData t'.scope.nodes = (arenaData t.scope.nodes).take nodes.val := by
  unfold term.Terms.rewind at h
  obtain ⟨hm, _, h⟩ := bind_eq_ok h
  obtain ⟨ps, _, h⟩ := bind_eq_ok h
  obtain ⟨us, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨answer, s⟩, hs, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact storage_rewind_node_spec hnw hs

theorem terms_rewind_spec {t t' nodes levels}
    (hnw : ArenaWF t.scope.nodes) (hmw : ArenaWF t.scope.meta) (huw : ArenaWF t.u.levels)
    (h : term.Terms.rewind t (nodes, levels) = ok t') :
    arenaData t'.scope.nodes = (arenaData t.scope.nodes).take nodes.val ∧
      arenaData t'.scope.meta = (arenaData t.scope.meta).take nodes.val ∧
      arenaData t'.u.levels = (arenaData t.u.levels).take levels.val := by
  unfold term.Terms.rewind at h
  obtain ⟨hm, _, h⟩ := bind_eq_ok h
  obtain ⟨ps, _, h⟩ := bind_eq_ok h
  obtain ⟨us, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨answer, s⟩, hs, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨(storage_rewind_spec hnw hmw hs).1, (storage_rewind_spec hnw hmw hs).2, universes_rewind_spec huw hu⟩

/-- Public rewind preserves syntax, metadata and universe representation. -/
theorem terms_rewind_wf {t t' nodes levels}
    (hnw : ArenaWF t.scope.nodes) (hmw : ArenaWF t.scope.meta) (huw : ArenaWF t.u.levels)
    (h : term.Terms.rewind t (nodes, levels) = ok t') :
    ArenaWF t'.scope.nodes ∧ ArenaWF t'.scope.meta ∧ ArenaWF t'.u.levels := by
  unfold term.Terms.rewind at h
  obtain ⟨hm, _, h⟩ := bind_eq_ok h
  obtain ⟨ps, _, h⟩ := bind_eq_ok h
  obtain ⟨us, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨answer, s⟩, hs, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp [massert] at h
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨(storage_rewind_wf hnw hmw hs).1, (storage_rewind_wf hnw hmw hs).2, universes_rewind_wf huw hu⟩

/-- Checkpoints record the logical lengths rather than the allocation layout. -/
theorem checkpoint_spec {t nodes levels}
    (hnw : BaseWF (alloc.sync.Arc.deref t.scope.nodes.base))
    (huw : BaseWF (alloc.sync.Arc.deref t.u.levels.base))
    (h : term.Terms.checkpoint t = ok (nodes, levels)) :
    nodes.val = (arenaData t.scope.nodes).length ∧
      levels.val = (arenaData t.u.levels).length := by
  unfold term.Terms.checkpoint at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨Kernel.Proof.Levels.arena_len hn hnw, Kernel.Proof.Levels.arena_len hl huw⟩

/-- Rewinding scratch storage preserves every slot in a footprint below the checkpoint. -/
theorem terms_rewind_preserves {t t' nodes levels env footprint}
    (hnw : ArenaWF t.scope.nodes) (hmw : ArenaWF t.scope.meta) (huw : ArenaWF t.u.levels)
    (h : term.Terms.rewind t (nodes, levels) = ok t')
    (hn : ∀ i ∈ footprint.nodes, i < nodes.val)
    (hu : ∀ i ∈ footprint.levels, i < levels.val) :
    ScratchPreserves footprint t t' env env := by
  obtain ⟨he, hm, hl⟩ := terms_rewind_spec hnw hmw huw h
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · intro i hi
    rw [he, List.getElem?_take_of_lt (hn i hi)]
  · intro i hi
    rw [hl, List.getElem?_take_of_lt (hu i hi)]

/-- Taking an extended arena back to its original length restores its logical contents. -/
theorem arena_take_eq {α : Type} {a b : verified_arena.Arena α} (he : ArenaExtends a b) :
    (arenaData b).take (arenaData a).length = arenaData a := by
  apply List.ext_getElem?
  intro i
  by_cases hlt : i < (arenaData a).length
  · rw [List.getElem?_take_of_lt hlt]
    have hi : (arenaData a)[i]? = some (arenaData a)[i] := by simp
    exact (he i _ hi).trans hi.symm
  · simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hlt),
      List.getElem?_eq_none_iff.mpr (show ((arenaData b).take (arenaData a).length).length ≤ i by simp; omega)]

/-- Rewinding a worker to a committed store's checkpoint restores that store's invariant. Private suffixes need not survive the rewind. -/
theorem TermsWF.rewind_to_committed {committed scratch result env locals nodes levels}
    (hw : TermsWF committed env locals) (hs : TermsWF scratch env locals)
    (hn : ArenaExtends committed.scope.nodes scratch.scope.nodes)
    (hm : ArenaExtends committed.scope.meta scratch.scope.meta)
    (hu : ArenaExtends committed.u.levels scratch.u.levels)
    (hc : term.Terms.checkpoint committed = ok (nodes, levels))
    (hr : term.Terms.rewind scratch (nodes, levels) = ok result) :
    TermsWF result env locals := by
  obtain ⟨hcn, hcu⟩ := checkpoint_spec hw.nodes.base hw.levels.storage.base hc
  obtain ⟨hrn, hrm, hru⟩ := terms_rewind_spec hs.nodes hs.metas hs.levels.storage hr
  obtain ⟨hnw, hmw, huw⟩ := terms_rewind_wf hs.nodes hs.metas hs.levels.storage hr
  apply hw.transport_data (hnw := hnw) (hmw := hmw) (huw := huw)
  · rw [hrn, hcn]
    exact arena_take_eq hn
  · rw [hrm, hcn, hw.lengths]
    exact arena_take_eq hm
  · rw [hru, hcu]
    exact arena_take_eq hu

end Kernel.Proof.Terms
