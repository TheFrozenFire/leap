import Proof.Nbe.LevelPrimitives
import Proof.Nbe.ReductionEta
import Proof.Nbe.NeedsBR
import Proof.Nbe.ReductionDefinition

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

private theorem levelEq_inv {W G Δ names self a b answer en u v}
    (hi : Inv W G Δ names self) (hu : (Rd.ofEngine names self).LvlReads a u)
    (hv : (Rd.ofEngine names self).LvlReads b v)
    (hc : nbe.Engine.level_eq self a b = ok (answer, en)) :
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (answer = true → u = v) := by
  obtain ⟨cu, hcu, rfl⟩ := hu
  obtain ⟨cv, hcv, rfl⟩ := hv
  obtain ⟨he, hw, sound⟩ := Levels.engine_level_eq_spec hi.store.universes hi.cache.levelEqs hcu hcv hc
  have state := level_eq_state hc
  have cache : Levels.LevelEqCacheWF names self.s.u.levels en.s.level_eqs := by
    simpa only [he] using hw
  refine ⟨?_, ?_, fun h => funext (sound h)⟩
  · rw [state]
    exact hi.levelStore self.s.u self.s.lists self.s.list_ids en.s.level_eqs (.refl _)
      hi.store.universes (fun _ _ h => h) hi.cache.listIds cache hi.store.bounds.lists
  · rw [state]
    exact (StoreExtends.levelStore (Rd.ofEngine names self) self.s.u self.s.lists
      self.s.list_ids en.s.level_eqs (.refl _) (fun _ _ h => h)).issued

private theorem slice_index {α} {s : Slice α} {i : Usize} {x}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem forall₂_at {α β} {R : α → β → Prop} {xs ys} {i : Nat} {x : α}
    (hr : List.Forall₂ R xs ys) (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  have hylt : i < ys.length := by rw [← hr.length_eq]; exact hxlt
  refine ⟨ys[i], List.getElem?_eq_getElem hylt, ?_⟩
  simpa only [List.get_eq_getElem, hxeq] using (List.forall₂_iff_get.mp hr).2 i hxlt hylt

private def levelLoopEngine : nbe.Engine ⊕ nbe.Engine → nbe.Engine
  | .inl en | .inr en => en

private theorem levelsEq_loop {W G Δ names} (a b : nbe.List) :
    ∀ iter self out, nbe.Engine.levels_eq_loop iter self a b = ok out →
    ∀ us vs, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads a us →
      (Rd.ofEngine names self).LvlsReads b vs → iter.end.val = us.length → us.length = vs.length →
      Inv W G Δ names (levelLoopEngine out) ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names (levelLoopEngine out)) ∧
      (∀ en, out = .inl en → ∀ j, iter.start.val ≤ j → j < us.length → us[j]? = vs[j]?) := by
  partial_induct nbe.Engine.levels_eq_loop
  intro loop ih iter self out hc us vs hi hu hv hend hlen
  obtain ⟨⟨next, iter'⟩, hn, hc⟩ := bind_eq_ok hc
  have advance := usize_range_next hn
  cases next with
  | none =>
    cases Result.ok_injective hc
    exact ⟨hi, .refl _, fun _ _ j hstart hj => by omega⟩
  | some i =>
    obtain ⟨rfl, hlt, hnext, hend'⟩ := advance
    obtain ⟨view, hview, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hview
    obtain ⟨ls, hls, hc⟩ := bind_eq_ok hc
    obtain ⟨l, hl, hc⟩ := bind_eq_ok hc
    obtain ⟨rs, hrs, hc⟩ := bind_eq_ok hc
    obtain ⟨r, hr, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨answer, en⟩, heq, hc⟩ := bind_eq_ok hc
    have lefts := view_levels_spec hu hls
    have rights := view_levels_spec hv hrs
    have hl' := slice_index hl
    have hr' := slice_index hr
    obtain ⟨u, hul, hlu⟩ := forall₂_at lefts hl'
    obtain ⟨v, hvr, hrv⟩ := forall₂_at rights hr'
    obtain ⟨hi', hx, sound⟩ := levelEq_inv hi hlu hrv heq
    dsimp! at hc
    split at hc
    · obtain ⟨hi'', hx', tail⟩ := ih _ _ _ hc us vs hi' (hx.lvls hu) (hx.lvls hv)
        (by rw [hend']; exact hend) hlen
      refine ⟨hi'', hx.trans hx', fun en hdone j hstart hj => ?_⟩
      by_cases he : j = iter.start.val
      · subst j
        rw [hul, hvr, sound (by assumption)]
      · exact tail en hdone j (by omega) hj
    · cases Result.ok_injective hc
      exact ⟨hi', hx, fun _ h => by cases h⟩

/-- Level-list equality preserves the evaluator and identifies the semantic argument lists. -/
theorem NeedsBR.levelsEq_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBR.LevelsEqSpec W names := by
  intro self a b out hc G Δ us vs hi hu hv
  unfold nbe.Engine.levels_eq at hc
  simp only [nbe.List.Insts.CoreCmpPartialEqList.eq, bind_ok] at hc
  split at hc
  · rename_i he
    have hab : a = b := of_decide_eq_true he
    cases Result.ok_injective hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hr _ => by
      cases hr; exact hu.functional (hab ▸ hv)⟩
  · obtain ⟨view, hview, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hview
    obtain ⟨ls, hls, hc⟩ := bind_eq_ok hc
    obtain ⟨rs, hrs, hc⟩ := bind_eq_ok hc
    have lefts := view_levels_spec hu hls
    have rights := view_levels_spec hv hrs
    split at hc
    · cases Result.ok_injective hc
      exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hr ht => by cases hr; cases ht⟩
    · rename_i he
      have hlen : us.length = vs.length := by
        have hraw : ls.val.length = rs.val.length := by simpa using he
        have hl := lefts.length_eq
        have hr := rights.length_eq
        omega
      obtain ⟨result, hloop, hc⟩ := bind_eq_ok hc
      obtain ⟨hi', hx, sound⟩ := levelsEq_loop a b _ _ _ hloop us vs hi hu hv
        lefts.length_eq hlen
      cases result with
      | inl en =>
        cases Result.ok_injective hc
        refine ⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ hr _ => ?_⟩
        cases hr
        apply List.ext_getElem?
        intro j
        by_cases hj : j < us.length
        · exact sound en rfl j (by simp) hj
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      | inr en =>
        cases Result.ok_injective hc
        exact ⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ hr ht => by cases hr; cases ht⟩

end Kernel.Proof.Nbe
