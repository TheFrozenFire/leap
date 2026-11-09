import Proof.Nbe.LevelSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Parameter-level construction preserves the evaluator and reads each declared parameter. -/
theorem parameterLevels_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.ParameterLevelsSpec W names := by
  intro self ps cps levels u hp hc G Δ hi
  have hp' : Levels.ParamsRead names ps.val cps := by
    rw [hi.world.nameKeys]
    exact hp
  obtain ⟨hw, he, hr⟩ := Levels.param_levels_spec (ps := alloc.vec.Vec.deref ps) hi.store.universes
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hp') hc
  have hs := StoreExtends.levelStore (Rd.ofEngine names self) u self.s.lists
    self.s.list_ids self.s.level_eqs he (fun _ _ h => h)
  refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
    hi.levelStore u self.s.lists self.s.list_ids self.s.level_eqs he hw
      (fun _ _ h => h) hi.cache.listIds (hi.cache.levelEqs.mono he) hi.store.bounds.lists, hs.issued, ?_⟩
  intro result hresult
  cases hresult
  have hr' := hr.imp (fun l c h =>
    (show (Rd.ofEngine names {self with s := {self.s with u}}).LvlReads l
      (fun φ => ConLeche.Level.eval φ c) from ⟨c, h, rfl⟩))
  simpa only [List.forall₂_map_right_iff, List.map_map, Function.comp_def,
    paramLevels, ConLeche.Level.eval] using hr'

/-- Level equality changes only its cache. -/
theorem level_eq_state {self self' : nbe.Engine} {a b answer}
    (h : nbe.Engine.level_eq self a b = ok (answer, self')) :
    self' = {self with s := levelStore self.s self.s.u self.s.lists self.s.list_ids self'.s.level_eqs} := by
  unfold nbe.Engine.level_eq at h
  split at h
  · cases Result.ok_injective h
    rfl
  · simp only [lift, bind_ok] at h
    obtain ⟨hit, _, h⟩ := bind_eq_ok h
    cases hit with
    | some cached =>
      cases Result.ok_injective h
      rfl
    | none =>
      obtain ⟨result, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, cache⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl

/-- Equality of stored levels certifies equality at every universe valuation. -/
theorem levelEq_spec {W G Δ names self a b answer self' u v}
    (hi : Inv W G Δ names self)
    (hu : (Rd.ofEngine names self).LvlReads a u)
    (hv : (Rd.ofEngine names self).LvlReads b v)
    (hc : nbe.Engine.level_eq self a b = ok (answer, self')) :
    EnginePost W names G Δ self (.Ok answer, self') (fun _ _ _ result => result = true → u = v) := by
  obtain ⟨cu, hcu, rfl⟩ := hu
  obtain ⟨cv, hcv, rfl⟩ := hv
  obtain ⟨he, hw, hsound⟩ := Levels.engine_level_eq_spec hi.store.universes hi.cache.levelEqs hcu hcv hc
  have hstate := level_eq_state hc
  have hw' : Levels.LevelEqCacheWF names self.s.u.levels self'.s.level_eqs := by
    simpa only [he] using hw
  have hs := StoreExtends.levelStore (Rd.ofEngine names self) self.s.u self.s.lists
    self.s.list_ids self'.s.level_eqs (.refl _) (fun _ _ h => h)
  refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, ?_, ?_, ?_⟩
  · rw [hstate]
    exact hi.levelStore self.s.u self.s.lists self.s.list_ids self'.s.level_eqs
      (.refl _) hi.store.universes (fun _ _ h => h) hi.cache.listIds hw' hi.store.bounds.lists
  · rw [hstate]
    exact hs.issued
  · intro result hr ht
    cases hr
    funext φ
    exact hsound ht φ

/-- Equality with canonical zero decides semantic zero at every valuation. -/
theorem levelEqZero_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.LevelEqZeroSpec W names := by
  intro self l equal self' hc G Δ u hi hu
  obtain ⟨cu, hcu, rfl⟩ := hu
  have hcomplete := (Levels.engine_level_eq_zero_spec hi.store.universes hi.cache.levelEqs hcu hc).2.2
  obtain ⟨G', Δ', hg, hf, hi', hs, hp⟩ :=
    levelEq_spec hi ⟨cu, hcu, rfl⟩ ⟨.zero, hi.store.universes.zero_reads, rfl⟩ hc
  refine ⟨G', Δ', hg, hf, hi', hs, ?_⟩
  intro result hr
  cases hr
  constructor
  · exact hp equal rfl
  · intro he
    apply hcomplete.mpr
    intro φ
    exact congrFun he φ

/-- Equality for interned universe lists is structural list equality. -/
theorem levelList_eq_spec : Model.EqSpec (Slice.Insts.CoreCmpEq core.cmp.EqU32) := by
  classical
  intro a b
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a b = _
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a b
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, WP.spec_ok])
  cases hc : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a b with
  | ret answer =>
    rw [hc, WP.spec_ok] at hs
    congr 1
    cases answer <;> by_cases he : a = b <;> simp_all
  | vis i k => simp [hc] at hs
  | div => simp [hc] at hs

private theorem clone_level_list (xs : List U32) :
    StdModel.cloneList core.clone.CloneU32 xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [StdModel.cloneList, core.clone.CloneU32, bind_ok, ih]

/-- Level-list interning preserves the evaluator and its levelwise readings. -/
theorem levelList_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.LevelListSpec W names := by
  intro self levels l self' hc G Δ us hi hus
  unfold nbe.Engine.list at hc
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  have hlookup : Model.FiniteMap.lookup self.s.list_ids.contents levels = hit := by
    simpa only [std.collections.hash.map.HashMap.get,
      show Box.Insts.CoreBorrowBorrow (Slice U32) alloc.alloc.Global =
        ⟨fun k => ok k⟩ from rfl,
      Model.search_identity _ levelList_eq_spec, bind_ok, Model.FiniteMap.lookup,
      Result.ok.injEq] using hh
  cases hit with
  | some found =>
    cases Result.ok_injective hc
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr => by cases hr; exact ⟨levels, hi.cache.listIds levels l hlookup, hus⟩⟩
  | none =>
    obtain ⟨i, hid, hc⟩ := bind_eq_ok hc
    obtain ⟨copied, hcopy, hc⟩ := bind_eq_ok hc
    have hcopied : copied = levels := by
      simp only [core.convert.IntoFrom.into,
        BoxSlice.Insts.CoreConvertFromShared0Slice.from, clone_level_list, bind_ok] at hcopy
      rw [Slice.eq_iff]
      simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse] using
        congrArg Slice.val (Result.ok_injective hcopy).symm
    subst copied
    obtain ⟨lists, hpush, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨old, ids⟩, hins, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    have hv := vec_push hpush
    have hiv : l.val = self.s.lists.val.length := (id_val hid).trans (alloc.vec.Vec.len_val _)
    have hnew : lists.val[l.val]? = some levels := by simp [hv, hiv]
    have hl : ∀ (j : Nat) ls, self.s.lists.val[j]? = some ls → lists.val[j]? = some ls := by
      intro j ls hj
      rw [hv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    have hids : ∀ b l, Model.FiniteMap.lookup ids.contents b = some l →
        lists.val[l.val]? = some b := by
      intro b l hb
      rw [Terms.map_insert_contents levelList_eq_spec hins] at hb
      by_cases he : b = levels
      · subst b
        rw [Model.FiniteMap.lookup_put_same] at hb
        cases hb
        exact hnew
      · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at hb
        exact hl _ _ (hi.cache.listIds b l hb)
    have hs := StoreExtends.levelStore (Rd.ofEngine names self) self.s.u lists ids self.s.level_eqs
      (.refl _) hl
    have hlb : lists.val.length ≤ U32.max - 1 := by
      have := id_lt_stuck hid
      simp only [hv, List.length_append, List.length_singleton]
      omega
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
      hi.levelStore self.s.u lists ids self.s.level_eqs (.refl _) hi.store.universes
        hl hids hi.cache.levelEqs hlb, hs.issued, ?_⟩
    intro result hr
    cases hr
    exact ⟨levels, hnew, hus⟩

end Kernel.Proof.Nbe
