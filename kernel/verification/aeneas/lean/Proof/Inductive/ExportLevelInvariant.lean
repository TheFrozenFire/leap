import Proof.Nbe.UniverseSupportReplay
import Proof.Inductive.WorldClosure
import Proof.Inductive.ExportLevel
import Proof.Inductive.CheckerDefeq
import Proof.Nbe.NeedsBE
import Proof.Nbe.NodeCongr

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- A declaration slot keeps its reading when terms are appended. -/
theorem slotReads_terms_mono {t t' e i slot} (h : SlotReads t e i slot)
    (growth : ReadingExtends t t' e e) : SlotReads t' e i slot := by
  cases h with
  | missing hi hl => exact .missing hi hl
  | present hi hl hr => exact .present hi hl (hr.mono growth)

/-- The environment keeps its reading when terms are appended. -/
theorem environmentReads_terms_mono {t t' e image} (h : EnvironmentReads t e image)
    (growth : ReadingExtends t t' e e) : EnvironmentReads t' e image := by
  cases h with
  | image hb hs => exact .image hb (hs.imp fun _ _ h => slotReads_terms_mono h growth)

/-- The installer invariant survives appended terms. -/
theorem installer_terms_mono {t t' e image} (h : InstallerInvariant t e image)
    (growth : ReadingExtends t t' e e)
    (nodes : ArenaWF t'.scope.nodes) (levels : ArenaWF t'.u.levels) : InstallerInvariant t' e image :=
  ⟨environmentReads_terms_mono h.reading growth,
    ⟨h.lookup.keys, h.lookup.names, h.lookup.unique, h.lookup.nameStorage,
      nodes, levels, h.lookup.declarations, h.lookup.displayStorage⟩,
    h.constructors, h.recursors, h.rules, h.projections⟩

/-- An arena extension keeps the old occupied prefix. -/
theorem prefix_of_arenaExtends {α : Type} {a b : verified_arena.Arena α} (h : ArenaExtends a b) :
    arenaData a <+: arenaData b := by
  have hlen : (arenaData a).length ≤ (arenaData b).length := by
    rcases Nat.eq_zero_or_pos (arenaData a).length with h0 | hpos
    · omega
    · have hl := h ((arenaData a).length - 1) _ (List.getElem?_eq_getElem (by omega))
      have := (List.getElem?_eq_some_iff.mp hl).1
      omega
  refine ⟨(arenaData b).drop (arenaData a).length, List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < (arenaData a).length
  · rw [List.getElem?_append_left hi]
    rw [List.getElem?_eq_getElem hi]
    exact (h i _ (List.getElem?_eq_getElem hi)).symm
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1
    omega

/-- The world of an engine whose term storage became `t'` by appending term-universe levels: the same nodes, declarations and gate, and the levels of `t'`. -/
noncomputable def worldWithLevels (W : World) (en : nbe.Engine) (t' : term.Terms) : World :=
  { W with level := NeedsBE.sourceLevels {en with t := t'}, terms := t' }

/-- Appending term-universe levels keeps the evaluator invariant in the world of the new levels, which extends the old world by those levels only. -/
theorem inv_withLevels {W G Δ names} {en : nbe.Engine} {t' : term.Terms} {locals}
    (gate : Needs.NativeTermsFrame) (h : Inv W G Δ names en)
    (scope : t'.scope = en.t.scope) (levels : arenaData en.t.u.levels <+: arenaData t'.u.levels)
    (hw : Terms.TermsWF t' en.env locals) :
    TermsWorldExtends W (worldWithLevels W en t') en.t t' en.env ∧
      Inv (worldWithLevels W en t') G Δ names {en with t := t'} := by
  have closed := inv_closed h
  have levelGrowth := arenaExtends_of_prefix levels
  have reads : ∀ j u, W.level j = some u → (worldWithLevels W en t').level j = some u := by
    intro j u hj
    obtain ⟨u', hr, rfl⟩ := h.world.levels j u hj
    rw [h.world.nameKeys] at hr
    have hr' : LevelReads en.env.name_keys t'.u.levels j u' := hr.mono (.refl _) levelGrowth
    have hex : ∃ u, LevelReads en.env.name_keys t'.u.levels j u := ⟨u', hr'⟩
    simp only [worldWithLevels, NeedsBE.sourceLevels, dite_eq_left hex]
    rw [hr'.functional hex.choose_spec]
  have extends_ : WorldExtends W (worldWithLevels W en t') :=
    ⟨fun _ _ h => h, reads, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩
  refine ⟨⟨extends_, rfl, rfl, fun _ _ h => .inl h, ?_⟩, ?_⟩
  · intro j value hj
    by_cases old : j.val < (arenaData en.t.u.levels).length
    · left
      obtain ⟨node, hnode⟩ : ∃ node, (arenaData en.t.u.levels)[j.val]? = some node :=
        ⟨_, List.getElem?_eq_getElem old⟩
      obtain ⟨u, hu, hW⟩ := h.world.levelsComplete j node hnode
      rw [reads j _ hW] at hj
      cases hj
      exact hW
    · right
      refine ⟨by omega, ?_⟩
      simp only [worldWithLevels, NeedsBE.sourceLevels] at hj
      split at hj
      · rename_i hex
        cases hj
        exact ⟨hex.choose, hex.choose_spec, rfl⟩
      · cases hj
  · refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree,
      h.frame.created, h.frame.termLocals, h.frame.recorded⟩, h.current, h.scope, ?_,
      ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines,
        h.store.universes, h.store.strings, h.store.bounds, h.store.frameStorage⟩,
      h.cache.replay extends_ closed, ?_, ?_, ?_, ?_, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, h.memoPrefixes.congr rfl, h.localFresh⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr, extends_.derives closed he⟩
    · refine ⟨h.world.nameKeys, ?_, ?_, h.world.decls, ?_, h.world.known, h.world.natOp, ?_, ?_,
        h.world.natConstructors, rfl, h.world.environment, h.world.constructorFields,
        h.declarationUniverses_replay extends_ rfl⟩
      · intro view e n hv hn
        cases Result.ok_injective hv
        apply h.world.terms _ e n rfl
        simpa only [nbe.View.node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, scope] using hn
      · intro j u hj
        simp only [worldWithLevels, NeedsBE.sourceLevels] at hj
        split at hj
        · rename_i hex
          cases hj
          exact ⟨hex.choose, by simpa only [h.world.nameKeys] using hex.choose_spec, rfl⟩
        · cases hj
      · obtain ⟨image, installer⟩ := h.world.installer
        exact ⟨image, installer_terms_mono installer ⟨by rw [scope]; exact .refl _, levelGrowth, .refl _⟩ hw.nodes hw.levels.storage⟩
      · intro n hn
        exact h.world.authorized n (gate en.t t' en.env n
          ⟨h.world.installer.choose, h.world.installer.choose_spec.reading⟩
          h.termStore.choose_spec.1.nodes hw.nodes h.termStore.choose_spec.1.levels.storage hw.levels.storage
          (by rw [scope]) levels hn)
      · exact NeedsBE.levelsComplete_of_construction hw.levels rfl
    · exact HandlesOK.congr (W := W) (W' := worldWithLevels W en t') rfl h.handles
    · exact FrameTermScopes.congr (W := W) (W' := worldWithLevels W en t') rfl h.termScopes
    · exact StorePrefixInv.congr (W := W) (W' := worldWithLevels W en t') rfl h.prefixes
    · obtain ⟨_, _, nodes, metas, sub, bound⟩ := h.termStore
      refine ⟨locals, hw, by simpa only [scope] using nodes, by simpa only [scope] using metas, ?_, by simpa only [scope] using bound⟩
      intro e n hn
      rw [scope]
      exact sub e n hn

/-- Universe export returns the exact structural universe of its input evaluator level, appends only term-universe levels, and keeps the evaluator invariant in the world of the new levels. -/
theorem checker_export_level {W names} (gate : Needs.NativeTermsFrame)
    {before after : nbe.Engine} {level result value G Δ locals}
    (h : nbe.Engine.export_level before level = ok (result, after))
    (inv : Inv W G Δ names before) (hw : Terms.TermsWF before.t before.env locals)
    (reading : LevelReads before.env.name_keys before.s.u.levels level value) :
    CheckerPost W names G Δ before (.Ok result, after) locals
      (fun _ _ _ _ index => LevelReads after.env.name_keys after.t.u.levels index value) := by
  obtain ⟨frame, wf, growth, levelRead⟩ := export_level_terms_spec locals _ _ _ _ _ hw inv.store.universes.storage reading h
  have scope := export_level_scope locals _ _ _ _ _ hw inv.store.universes.storage reading h
  have levels := prefix_of_arenaExtends growth.levels
  obtain ⟨extends_, invariant⟩ := inv_withLevels gate inv scope levels wf
  intro index positive
  cases positive
  have carry : Needs.StoreInvariantPreserved before after := by
    intro assignment _ source
    obtain ⟨state, preserved, _, _⟩ := export_level_spec assignment _ _ _ _ _ source inv.store.universes.storage reading h
    simpa only [congrArg nbe.Engine.env state] using preserved
  rw [frame] at invariant carry ⊢
  refine ⟨worldWithLevels W before after.t, extends_, rfl, rfl, by rw [scope], levels, carry, wf,
    G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, invariant, EngineExtends.refl _, levelRead⟩

end Kernel.Proof.Inductive
