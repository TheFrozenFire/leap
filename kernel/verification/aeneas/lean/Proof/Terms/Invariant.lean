import Proof.Terms.Metadata
import Proof.Terms.Storage
import Proof.Terms.Construction
import Proof.Levels.Initialization

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The term arena is topologically ordered, has one correct metadata record per node, and has readings for every occupied handle. Universe storage satisfies its own invariant. Interner hints and the free-name cache are checked against storage before reuse. -/
structure TermsWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop where
  levels : Kernel.Proof.Levels.UniversesWF env.name_keys t.u
  lengths : (arenaData t.scope.nodes).length = (arenaData t.scope.meta).length
  earlier : ∀ i node, (arenaData t.scope.nodes)[i]? = some node → Earlier node i
  reads : ∀ i node, (arenaData t.scope.nodes)[i.val]? = some node → ∃ x, ExprReads t env locals i x
  metadata : MetadataWF t env locals
  nodes : ArenaWF t.scope.nodes
  metas : ArenaWF t.scope.meta

/-- A change of physical storage layout preserves the invariant when all logical contents agree. -/
theorem TermsWF.transport_data {t t' env locals} (hw : TermsWF t env locals)
    (hn : arenaData t'.scope.nodes = arenaData t.scope.nodes)
    (hm : arenaData t'.scope.meta = arenaData t.scope.meta)
    (hu : arenaData t'.u.levels = arenaData t.u.levels)
    (hnw : ArenaWF t'.scope.nodes) (hmw : ArenaWF t'.scope.meta)
    (huw : ArenaWF t'.u.levels) : TermsWF t' env locals := by
  have he : ReadingExtends t t' env env :=
    ⟨fun _ _ hi => by simpa [hn] using hi,
      fun _ _ hi => by simpa [hu] using hi, .refl _⟩
  refine ⟨?_, by simpa [hn, hm] using hw.lengths,
    fun i node hi => hw.earlier i node (by simpa [hn] using hi), ?_, ?_, hnw, hmw⟩
  · refine ⟨by simpa [hu] using hw.levels.zero,
      fun i node hi => hw.levels.earlier i node (by simpa [hu] using hi), ?_, huw⟩
    intro i node hi
    obtain ⟨u, hr⟩ := hw.levels.reads i node (by simpa [hu] using hi)
    exact ⟨u, hr.mono (.refl _) he.levels⟩
  · intro i node hi
    obtain ⟨x, hr⟩ := hw.reads i node (by simpa [hn] using hi)
    exact ⟨x, hr.mono he⟩
  · intro i x m hr hmeta
    obtain ⟨node, hi, _⟩ := exprReads_node hr
    obtain ⟨y, hy⟩ := hw.reads i node (by simpa [hn] using hi)
    rw [hr.functional (hy.mono he)]
    exact hw.metadata i y m hy (by simpa [hm] using hmeta)

/-- Changing caches and bookkeeping preserves the invariant when the three physical arenas agree. -/
theorem TermsWF.transport {t t' env locals} (hw : TermsWF t env locals)
    (hn : t'.scope.nodes = t.scope.nodes) (hm : t'.scope.meta = t.scope.meta)
    (hu : t'.u.levels = t.u.levels) : TermsWF t' env locals := by
  exact hw.transport_data (congrArg arenaData hn) (congrArg arenaData hm)
    (congrArg arenaData hu) (by simpa only [hn] using hw.nodes) (by simpa only [hm] using hw.metas)
    (by simpa only [hu] using hw.levels.storage)

/-- Fork and commit preserve the logical term-store invariant. -/
theorem TermsWF.fork {t t' env locals} (hw : TermsWF t env locals)
    (h : term.Terms.fork t = ok t') : TermsWF t' env locals := by
  obtain ⟨hn, hm, hu⟩ := terms_fork_spec h
  obtain ⟨hnw, hmw, huw⟩ := terms_fork_wf hw.nodes hw.metas hw.levels.storage h
  exact hw.transport_data hn hm hu hnw hmw huw

theorem TermsWF.freeze {t t' env locals} (hw : TermsWF t env locals)
    (h : term.Terms.freeze t = ok t') : TermsWF t' env locals := by
  obtain ⟨hn, hm, hu⟩ := terms_freeze_spec h
  obtain ⟨hnw, hmw, huw⟩ := terms_freeze_wf hw.nodes hw.metas hw.levels.storage h
  exact hw.transport_data hn hm hu hnw hmw huw

/-- Appending a well-formed node and its correct metadata preserves the term-store invariant. -/
theorem TermsWF.append_data {t env locals node x metadata s'} {i : U32}
    (hw : TermsWF t env locals) (hr : NodeReads t env locals node x)
    (he : Earlier node (arenaData t.scope.nodes).length) (hm : MetaReads metadata x)
    (hi : i.val = (arenaData t.scope.nodes).length)
    (hn : arenaData s'.nodes = arenaData t.scope.nodes ++ [node])
    (hmeta : arenaData s'.meta = arenaData t.scope.meta ++ [metadata])
    (hnw : ArenaWF s'.nodes) (hmw : ArenaWF s'.meta) :
    TermsWF {t with scope := s'} env locals := by
  have hlength := hw.lengths
  have hg : ReadingExtends t {t with scope := s'} env env :=
    ⟨arenaExtends_of_prefix (by rw [hn]; exact List.prefix_append _ _), .refl _, .refl _⟩
  have hread : ExprReads {t with scope := s'} env locals i x :=
    (hr.mono hg).at (by simp [hn, hi])
  refine ⟨hw.levels, by simp [hn, hmeta, hw.lengths], ?_, ?_, ?_, hnw, hmw⟩
  · intro j stored hj
    rw [hn] at hj
    by_cases hlt : j < (arenaData t.scope.nodes).length
    · rw [List.getElem?_append_left hlt] at hj
      exact hw.earlier j stored hj
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hj
      have hidx := (List.getElem_of_getElem? hj).choose
      have heq : j = (arenaData t.scope.nodes).length := by simp only [List.length_singleton] at hidx; omega
      subst j
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst stored
      exact he
  · intro j stored hj
    rw [hn] at hj
    by_cases hlt : j.val < (arenaData t.scope.nodes).length
    · rw [List.getElem?_append_left hlt] at hj
      obtain ⟨y, hy⟩ := hw.reads j stored hj
      exact ⟨y, hy.mono hg⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hj
      have hidx := (List.getElem_of_getElem? hj).choose
      have heq : j.val = i.val := by simp only [List.length_singleton] at hidx; omega
      have hj' : j = i := UScalar.eq_of_val_eq heq
      subst j
      exact ⟨x, hread⟩
  · intro j y m hy hj
    by_cases hlt : j.val < (arenaData t.scope.nodes).length
    · have hs : (arenaData t.scope.nodes)[j.val]? = some (arenaData t.scope.nodes)[j.val] :=
        List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
      let stored := (arenaData t.scope.nodes)[j.val]
      obtain ⟨z, hz⟩ := hw.reads j stored hs
      rw [hy.functional (hz.mono hg)]
      apply hw.metadata j z m hz
      rw [hmeta, List.getElem?_append_left (by omega)] at hj
      exact hj
    · rw [hmeta, List.getElem?_append_right (by omega)] at hj
      have hidx := (List.getElem_of_getElem? hj).choose
      have heq : j.val = i.val := by simp only [List.length_singleton] at hidx; omega
      have hj' : j = i := UScalar.eq_of_val_eq heq
      subst j
      obtain rfl := hy.functional hread
      have hm' : m = metadata := by simpa [hi, ← hw.lengths] using hj.symm
      subst m
      exact hm

/-- The append operation preserves the term invariant under its node and metadata preconditions. -/
theorem TermsWF.append {t env locals node x metadata i s'}
    (hw : TermsWF t env locals) (hr : NodeReads t env locals node x)
    (he : Earlier node (arenaData t.scope.nodes).length) (hm : MetaReads metadata x)
    (h : scope_backend.Storage.append t.scope node metadata = ok (i, s')) :
    TermsWF {t with scope := s'} env locals := by
  obtain ⟨hi, hn, hmeta⟩ := append_spec hw.nodes.base h
  exact hw.append_data hr he hm hi hn hmeta
    (append_arena_wf hw.nodes hw.metas hw.lengths h).1
    (append_arena_wf hw.nodes hw.metas hw.lengths h).2

/-- The default term store has empty expression and metadata arenas and a canonical universe zero. -/
theorem terms_default_wf {t env locals}
    (h : term.Terms.Insts.CoreDefaultDefault.default = ok t) : TermsWF t env locals := by
  unfold term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, hs, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨instances, _, h⟩ := bind_eq_ok h
  obtain ⟨values, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hlevels := Kernel.Proof.Levels.universes_default_wf (names := env.name_keys) hu
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hs
  obtain ⟨nodes, hn, hs⟩ := bind_eq_ok hs
  obtain ⟨metas, hm, hs⟩ := bind_eq_ok hs
  obtain ⟨hints, _, hs⟩ := bind_eq_ok hs
  obtain ⟨cache, _, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have hnodes := Kernel.Proof.Levels.arena_default_empty hn
  have hmetas := Kernel.Proof.Levels.arena_default_empty hm
  refine ⟨hlevels, by simp [hnodes, hmetas], ?_, ?_, ?_,
    Levels.arena_default_wf hn, Levels.arena_default_wf hm⟩
  · intro i node hi
    simp [hnodes] at hi
  · intro i node hi
    simp [hnodes] at hi
  · intro i x m hr hmeta
    simp [hmetas] at hmeta

end Kernel.Proof.Terms
