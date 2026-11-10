import Proof.Terms.Arena
import Proof.Terms.Footprint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_len arena_push arena_push_extends)

namespace Kernel.Proof.Terms

theorem storage_fork_spec {s s'} (h : scope_backend.Storage.fork s = ok s') :
    arenaData s'.nodes = arenaData s.nodes ∧ arenaData s'.meta = arenaData s.meta := by
  unfold scope_backend.Storage.fork at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨arena_fork hn, arena_fork hm⟩

theorem storage_freeze_spec {s s' answer}
    (h : scope_backend.Storage.freeze s = ok (answer, s')) :
    arenaData s'.nodes = arenaData s.nodes ∧ arenaData s'.meta = arenaData s.meta := by
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨bn, nodes⟩, hn, h⟩ := bind_eq_ok h
  cases bn
  · cases Result.ok_injective h
    exact ⟨arena_freeze hn, rfl⟩
  · obtain ⟨⟨bm, metadata⟩, hm, h⟩ := bind_eq_ok h
    cases bm
    · cases Result.ok_injective h
      exact ⟨arena_freeze hn, arena_freeze hm⟩
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨arena_freeze hn, arena_freeze hm⟩

private theorem universes_fork {u u'} (h : term.Universes.fork u = ok u') :
    arenaData u'.levels = arenaData u.levels := by
  unfold term.Universes.fork at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_fork ha

private theorem universes_freeze {u u'} (h : term.Universes.freeze u = ok u') :
    arenaData u'.levels = arenaData u.levels := by
  unfold term.Universes.freeze at h
  obtain ⟨⟨_, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_freeze ha

/-- Forking preserves expression and universe syntax, independent of cache allocation. -/
theorem terms_fork_spec {t t'} (h : term.Terms.fork t = ok t') :
    arenaData t'.scope.nodes = arenaData t.scope.nodes ∧
      arenaData t'.scope.meta = arenaData t.scope.meta ∧
      arenaData t'.u.levels = arenaData t.u.levels := by
  unfold term.Terms.fork at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(storage_fork_spec hs).1, (storage_fork_spec hs).2, universes_fork hu⟩

theorem terms_fork_reads {t t' env locals index x}
    (hr : ExprReads t env locals index x) (h : term.Terms.fork t = ok t') :
    ExprReads t' env locals index x := by
  obtain ⟨hn, _, hu⟩ := terms_fork_spec h
  exact hr.mono ⟨fun _ _ hi => by simpa [hn] using hi,
    fun _ _ hi => by simpa [hu] using hi, .refl _⟩

/-- Committing a term store preserves all readings and metadata contents. -/
theorem terms_freeze_spec {t t'} (h : term.Terms.freeze t = ok t') :
    arenaData t'.scope.nodes = arenaData t.scope.nodes ∧
      arenaData t'.scope.meta = arenaData t.scope.meta ∧
      arenaData t'.u.levels = arenaData t.u.levels := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨_, s⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(storage_freeze_spec hs).1, (storage_freeze_spec hs).2, universes_freeze hu⟩

theorem terms_freeze_reads {t t' env locals index x}
    (hr : ExprReads t env locals index x) (h : term.Terms.freeze t = ok t') :
    ExprReads t' env locals index x := by
  obtain ⟨hn, _, hu⟩ := terms_freeze_spec h
  exact hr.mono ⟨fun _ _ hi => by simpa [hn] using hi,
    fun _ _ hi => by simpa [hu] using hi, .refl _⟩

/-- A frozen view is precisely the immutable base, rather than the private tail. -/
theorem frozen_spec {t frozen} (h : term.Terms.frozen t = ok frozen) :
    frozen.nodes = t.scope.nodes.base ∧ frozen.meta = t.scope.meta.base := by
  have he : ({ nodes := t.scope.nodes.base, «meta» := t.scope.meta.base } : term.Frozen) = frozen := by
    simpa [term.Terms.frozen, verified_arena.Arena.impl.base, lift, alloc.sync.Arc.clone] using h
  cases he
  exact ⟨rfl, rfl⟩

theorem frozen_node {t frozen node} {i : Nat} (h : term.Terms.frozen t = ok frozen)
    (hi : (baseData (alloc.sync.Arc.deref frozen.nodes))[i]? = some node) :
    (arenaData t.scope.nodes)[i]? = some node := by
  rw [(frozen_spec h).1] at hi
  have hlt := (List.getElem_of_getElem? hi).choose
  simpa [arenaData, List.getElem?_append_left hlt] using hi

/-- Forking and committing preserve the representation of both scope arenas. -/
theorem storage_fork_node_wf {s s'} (hnw : ArenaWF s.nodes)
    (h : scope_backend.Storage.fork s = ok s') : ArenaWF s'.nodes := by
  unfold scope_backend.Storage.fork at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_fork_wf hnw hn

theorem storage_freeze_node_wf {s s' answer} (hnw : ArenaWF s.nodes)
    (h : scope_backend.Storage.freeze s = ok (answer, s')) :
    ArenaWF s'.nodes := by
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨bn, nodes⟩, hn, h⟩ := bind_eq_ok h
  cases bn
  · cases Result.ok_injective h
    exact arena_freeze_wf hnw hn
  · obtain ⟨⟨bm, metadata⟩, hm, h⟩ := bind_eq_ok h
    cases bm
    · cases Result.ok_injective h
      exact arena_freeze_wf hnw hn
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact arena_freeze_wf hnw hn

theorem storage_fork_wf {s s'} (hnw : ArenaWF s.nodes) (hmw : ArenaWF s.meta)
    (h : scope_backend.Storage.fork s = ok s') : ArenaWF s'.nodes ∧ ArenaWF s'.meta := by
  unfold scope_backend.Storage.fork at h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨arena_fork_wf hnw hn, arena_fork_wf hmw hm⟩

theorem storage_freeze_wf {s s' answer} (hnw : ArenaWF s.nodes) (hmw : ArenaWF s.meta)
    (h : scope_backend.Storage.freeze s = ok (answer, s')) :
    ArenaWF s'.nodes ∧ ArenaWF s'.meta := by
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨bn, nodes⟩, hn, h⟩ := bind_eq_ok h
  cases bn
  · cases Result.ok_injective h
    exact ⟨arena_freeze_wf hnw hn, hmw⟩
  · obtain ⟨⟨bm, metadata⟩, hm, h⟩ := bind_eq_ok h
    cases bm
    · cases Result.ok_injective h
      exact ⟨arena_freeze_wf hnw hn, arena_freeze_wf hmw hm⟩
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨arena_freeze_wf hnw hn, arena_freeze_wf hmw hm⟩

theorem universes_fork_wf {u u'} (hw : ArenaWF u.levels)
    (h : term.Universes.fork u = ok u') : ArenaWF u'.levels := by
  unfold term.Universes.fork at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_fork_wf hw ha

theorem universes_freeze_wf {u u'} (hw : ArenaWF u.levels)
    (h : term.Universes.freeze u = ok u') : ArenaWF u'.levels := by
  unfold term.Universes.freeze at h
  obtain ⟨⟨_, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_freeze_wf hw ha

/-- Term-store forks retain valid physical syntax, metadata, and universe storage. -/
theorem terms_fork_wf {t t'} (hnw : ArenaWF t.scope.nodes) (hmw : ArenaWF t.scope.meta)
    (huw : ArenaWF t.u.levels) (h : term.Terms.fork t = ok t') :
    ArenaWF t'.scope.nodes ∧ ArenaWF t'.scope.meta ∧ ArenaWF t'.u.levels := by
  unfold term.Terms.fork at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(storage_fork_wf hnw hmw hs).1, (storage_fork_wf hnw hmw hs).2,
    universes_fork_wf huw hu⟩

theorem terms_freeze_wf {t t'} (hnw : ArenaWF t.scope.nodes) (hmw : ArenaWF t.scope.meta)
    (huw : ArenaWF t.u.levels) (h : term.Terms.freeze t = ok t') :
    ArenaWF t'.scope.nodes ∧ ArenaWF t'.scope.meta ∧ ArenaWF t'.u.levels := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨_, s⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨(storage_freeze_wf hnw hmw hs).1, (storage_freeze_wf hnw hmw hs).2,
    universes_freeze_wf huw hu⟩

end Kernel.Proof.Terms
