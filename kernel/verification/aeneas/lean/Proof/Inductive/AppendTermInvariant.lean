import Proof.Nbe.UniverseSupportReplay
import Proof.Nbe.MemoPrefixWorld
import Proof.Nbe.TermRoots
import Proof.Inductive.ExportLevelInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- A view whose frozen nodes are a storage prefix returns the corresponding stored node. -/
theorem view_node_stored {view : nbe.View} {e node}
    (storage : ArenaWF view.t.scope.nodes)
    (occupied : view.nodes.val <+: arenaData view.t.scope.nodes)
    (read : nbe.View.node view e = ok node) :
    (arenaData view.t.scope.nodes)[e.val]? = some node := by
  unfold nbe.View.node at read
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at read
  cases frozen : view.nodes.val[e.val]? with
  | some n =>
    simp only [frozen, bind_ok] at read
    cases Result.ok_injective read
    obtain ⟨tail, eq⟩ := occupied
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp frozen).1]
    exact frozen
  | none =>
    simp only [frozen, bind_ok, term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at read
    simpa only [U32.cast_Usize_val_eq] using Terms.node_index read storage

/-- The mathematical world after syntax is appended to an engine's term arenas. -/
noncomputable def worldWithTerms (W : World) (en : nbe.Engine) (t' : term.Terms) : World :=
  { W with
    node := fun id => (arenaData t'.scope.nodes)[id.val]?
    level := NeedsBE.sourceLevels {en with t := t'}
    terms := t' }

/-- Appending syntax preserves the evaluator invariant when its existing expression references occupy the source world. -/
theorem inv_withTerms {W G Δ names} {en : nbe.Engine} {t' : term.Terms} {locals}
    (gate : Needs.NativeTermsFrame) (h : Inv W G Δ names en)
    (nodes : arenaData en.t.scope.nodes <+: arenaData t'.scope.nodes)
    (metas : arenaData en.t.scope.meta <+: arenaData t'.scope.meta)
    (levels : arenaData en.t.u.levels <+: arenaData t'.u.levels)
    (hw : Terms.TermsWF t' en.env locals)
    (bound : (arenaData t'.scope.nodes).length ≤ U32.max) :
    TermsWorldExtends W (worldWithTerms W en t') en.t t' en.env ∧
      Inv (worldWithTerms W en t') G Δ names {en with t := t'} := by
  have roots := h.termRoots
  have closed := inv_closed h
  have growth : ReadingExtends en.t t' en.env en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, .refl _⟩
  have nodeRead : ∀ id node, W.node id = some node → (worldWithTerms W en t').node id = some node := by
    intro id node hn
    exact growth.nodes _ _ (h.termStore.choose_spec.2.2.2.1 id node hn)
  have levelRead : ∀ j u, W.level j = some u → (worldWithTerms W en t').level j = some u := by
    intro j u hj
    obtain ⟨u', hr, rfl⟩ := h.world.levels j u hj
    rw [h.world.nameKeys] at hr
    have hr' := hr.mono (.refl _) growth.levels
    have hex : ∃ u, LevelReads en.env.name_keys t'.u.levels j u := ⟨u', hr'⟩
    simp only [worldWithTerms, NeedsBE.sourceLevels, dite_eq_left hex]
    rw [hr'.functional hex.choose_spec]
  have extension : WorldExtends W (worldWithTerms W en t') :=
    ⟨nodeRead, levelRead, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩
  refine ⟨⟨extension, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro id node hn
    by_cases old : id.val < (arenaData en.t.scope.nodes).length
    · left
      have raw := List.getElem?_eq_getElem old
      obtain ⟨actual, source⟩ := Option.isSome_iff_exists.mp (stored_node_in_world h.world h.termStore.choose_spec.1.nodes raw)
      rw [nodeRead _ _ source] at hn
      cases hn
      exact source
    · exact .inr ⟨by omega, hn⟩
  · intro j value hj
    by_cases old : j.val < (arenaData en.t.u.levels).length
    · left
      obtain ⟨u, hu, hW⟩ := h.world.levelsComplete j _ (List.getElem?_eq_getElem old)
      rw [levelRead j _ hW] at hj
      cases hj
      exact hW
    · right
      refine ⟨by omega, ?_⟩
      simp only [worldWithTerms, NeedsBE.sourceLevels] at hj
      split at hj
      · rename_i hex
        cases hj
        exact ⟨hex.choose, hex.choose_spec, rfl⟩
      · cases hj
  · refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree,
      h.frame.created, h.frame.termLocals, h.frame.recorded⟩, h.current, h.scope, ?_,
      ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines,
        h.store.universes, ?_, h.store.bounds, h.store.frameStorage⟩,
      h.cache.replay extension closed, h.handles.replay extension closed roots,
      h.termScopes.replay extension closed roots, h.prefixes.replay extension closed roots, ?_,
      h.termRoots.replay extension, {h.clearable with }, h.memoPrefixes.world extension closed roots, h.localFresh⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr, extension.derives closed he⟩
    · refine ⟨h.world.nameKeys, ?_, ?_, h.world.decls, ?_, h.world.known, h.world.natOp, ?_, ?_,
        h.world.natConstructors, rfl, h.world.environment, h.world.constructorFields,
        h.declarationUniverses_replay extension rfl⟩
      · intro view id node hv hn
        cases Result.ok_injective hv
        exact view_node_stored hw.nodes (h.termStore.choose_spec.2.1.trans nodes) hn
      · intro j u hj
        simp only [worldWithTerms, NeedsBE.sourceLevels] at hj
        split at hj
        · rename_i hex
          cases hj
          exact ⟨hex.choose, by simpa only [h.world.nameKeys] using hex.choose_spec, rfl⟩
        · cases hj
      · obtain ⟨image, installer⟩ := h.world.installer
        exact ⟨image, installer_terms_mono installer growth hw.nodes hw.levels.storage⟩
      · intro n hn
        exact h.world.authorized n (gate en.t t' en.env n
          ⟨h.world.installer.choose, h.world.installer.choose_spec.reading⟩
          h.termStore.choose_spec.1.nodes hw.nodes h.termStore.choose_spec.1.levels.storage hw.levels.storage
          nodes levels hn)
      · exact NeedsBE.levelsComplete_of_construction hw.levels rfl
    · intro v e slot
      obtain ⟨str, old⟩ := h.store.strings v e slot
      exact ⟨str, nodeRead _ _ old⟩
    · exact ⟨locals, hw, h.termStore.choose_spec.2.1.trans nodes,
        h.termStore.choose_spec.2.2.1.trans metas, (fun _ _ hn => hn), bound⟩

end Kernel.Proof.Inductive
