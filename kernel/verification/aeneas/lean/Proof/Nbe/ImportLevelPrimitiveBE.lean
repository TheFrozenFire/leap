import Proof.Nbe.LevelSupport
import Proof.Nbe.NeedsBE
import Proof.Nbe.NeedsBT
import Proof.Nbe.PrefixSupportBE
import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating only the universe-import cache preserves every store reading. -/
theorem imported_store_extends (R : Rd)
    (imported : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with imported := imported }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the universe-import cache with justified entries preserves all cache evidence. -/
theorem CacheOK.setImported {W G} {R : Rd}
    (imported : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (himported : ∀ l r, Model.FiniteMap.lookup imported.contents l = some r →
      ∃ u, W.level l = some u ∧ R.LvlReads r u) :
    CacheOK W G ⟨R.names, { R.s with imported := imported }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with imported := imported }, R.environment⟩
  have hx : StoreExtends R R' := imported_store_extends R imported
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hu, hd⟩
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hu, hev⟩
  eval := fun k v ht => by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hu, hev⟩
  domains := fun v slot hs hd => by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains v slot hs hd
    exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
  whnf := fun v slot r hs hm => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hs hm
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  red := fun v slot r hs hm hr => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hs hm hr
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  equal := fun i hi k hk => by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩
  checked := fun k t hk => by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev⟩ := h.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha.mono hx, hτ.mono hx, hs, hu, hev⟩
  props := fun v b hp => by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha.mono hx, hev⟩
  constTypes := fun n l t ht => by
    obtain ⟨us, τ, hus, hτ, hs, hi, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hx.lvls hus, hτ.mono hx, hs, hi, hev⟩
  unfolded := fun n l t ht => by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hi, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hx.lvls hus, ha.mono hx, hb, hd, hk, hs, hl, hi, hev⟩
  rules := fun recursor rhs l t ht => by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hi, hev⟩ :=
      h.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl, ha.mono hx,
      hb, hi, hev⟩
  native := h.native
  signatures := h.signatures
  consts := fun k v hk => by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := h.consts k v hk
    exact ⟨subst, e, f, a, hkey, hx.subst hf, ha.mono hx, hb, hi, hev⟩
  literals := fun e v hl => by
    obtain ⟨a, ha, hb, hi, hev⟩ := h.literals e v hl
    exact ⟨a, ha.mono hx, hb, hi, hev⟩
  constInfer := fun k t l checked hk => by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hl, hτ, hb, hi, hct, hev⟩ :=
      h.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hx.subst hf, hn, hargs, hx.lvls hl, hτ.mono hx, hb,
      hi, hct, hev⟩
  stringTypes := h.stringTypes
  levelEqs := h.levelEqs.mono hx.levels
  scopes := h.scopes
  sorts := fun l v hl => by
    obtain ⟨u, hu, hv, hi⟩ := h.sorts l v hl
    exact ⟨u, hx.lvl hu, hv.mono hx, hi⟩
  natIds := fun b v hb => by
    obtain ⟨k, hk, hv, hi⟩ := h.natIds b v hb
    exact ⟨k, hk, hv.mono hx, hi⟩
  vars := fun k v hk => by
    obtain ⟨level, ty, τ, hkey, hty, hv, hu⟩ := h.vars k v hk
    exact ⟨level, ty, τ, hkey, hty.mono hx, hv.mono hx, hu⟩
  heads := fun k v hk => by
    obtain ⟨n, l, us, c, hkey, hus, hv, hi⟩ := h.heads k v hk
    exact ⟨n, l, us, c, hkey, hx.lvls hus, hv.mono hx, hi⟩
  apps := fun k v hk => by
    obtain ⟨f, a, hd, es, ca, hkey, hf, ha, hv, hu⟩ := h.apps k v hk
    exact ⟨f, a, hd, es, ca, hkey, hf.mono hx, ha.mono hx, hv.mono hx, hu⟩
  projApps := fun f elim v hl => by
    obtain ⟨hd, es, ce, hf, he, hv, hu⟩ := h.projApps f elim v hl
    exact ⟨hd, es, ce, hf.mono hx, he.mono hx, hv.mono hx, hu⟩
  extended := fun k e hk => by
    obtain ⟨parent, value, hkey, hp, hv, he, hu⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hx.isSome_env hp, hx.isSome_val hv, hx.isSome_env he, hu⟩
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
    refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
    rw [hx.vals _ _ hx']; rfl
  pruned := fun e node hn hp => by
    obtain ⟨σ, σ', hσ, hσ', hs, hc, hu⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hs, hc, hu⟩
  substIds := fun n l s hs => by
    obtain ⟨sb, d, us, hsb, hd, hus, hr, hi⟩ := h.substIds n l s hs
    exact ⟨sb, d, us, hx.substs _ _ hsb, hd, hx.lvls hus, hr.mono hx, hi⟩
  substLevels := fun s l r hl => by
    obtain ⟨f, u, hf, hu, hr⟩ := h.substLevels s l r hl
    exact ⟨f, u, hx.subst hf, hx.lvl hu, hx.lvl hr⟩
  substLists := fun s l r hl => by
    obtain ⟨f, us, hf, hus, hr⟩ := h.substLists s l r hl
    exact ⟨f, us, hx.subst hf, hx.lvls hus, hx.lvls hr⟩
  imported := fun l r hl => by
    obtain ⟨u, hu, hr⟩ := himported l r hl
    exact ⟨u, hu, hx.lvl hr⟩
  constLists := fun e l hl => by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing the universe-import cache with justified entries preserves the engine invariant. -/
theorem Inv.setImported {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (imported : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (himported : ∀ l r, Model.FiniteMap.lookup imported.contents l = some r →
      ∃ u, W.level l = some u ∧ (Rd.ofEngine names en).LvlReads r u) :
    Inv W G Δ names { en with s := { en.s with imported := imported } } := by
  have hx := imported_store_extends (Rd.ofEngine names en) imported
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setImported imported himported,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, {h.clearable with }, h.memoPrefixes.of_eq hx rfl rfl rfl rfl, h.localFresh⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
      h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn



end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- A source universe reading has the corresponding semantic reading in the world. -/
theorem StructuralWorldMatches.level_of_read {W names self j c}
    (hi : StructuralWorldMatches W names self) (hr : Spec.LevelReads names self.t.u.levels j c) :
    W.level j = some (fun φ => ConLeche.Level.eval φ c) := by
  obtain ⟨node, hnode, _⟩ := Levels.levelReads_node hr
  obtain ⟨c', hc', hw⟩ := hi.levelsComplete j node hnode
  rw [← hi.nameKeys] at hc'
  rw [hr.functional hc']
  exact hw

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- The import interner records the world level represented by its result. -/
theorem imported_insert {W G Δ names self j l u ids}
    (hi : Inv W G Δ names self)
    (hw : W.level j = some u) (hr : (Rd.ofEngine names self).LvlReads l u)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher self.s.imported j l = ok ids) :
    Inv W G Δ names {self with s := {self.s with imported := ids.2}} := by
  apply hi.setImported ids.2
  intro j' l' ht
  rw [Terms.map_insert_contents Terms.u32_eq_spec hins] at ht
  by_cases he : j' = j
  · subst j'
    rw [Model.FiniteMap.lookup_put_same] at ht
    cases ht
    exact ⟨u, hw, hr⟩
  · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
    exact hi.cache.imported j' l' ht

/-- Universe import preserves the frame, ghost and local table. -/
theorem importLevel_inv : ∀ (self : nbe.Engine) j l en,
    nbe.Engine.import_level self j = ok (l, en) → ∀ W G Δ names,
    Inv W G Δ names self → ∃ u, W.level j = some u ∧ Inv W G Δ names en ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlReads l u ∧ LocalFootprint 0 self en := by
  partial_induct nbe.Engine.import_level
  intro recurse ih self j l en hc W G Δ names hi
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  rw [Terms.map_get_lookup Terms.u32_eq_spec self.s.imported j] at hh
  have hh := Result.ok_injective hh
  cases hit with
  | some found =>
    cases Result.ok_injective hc
    obtain ⟨u, hw, hr⟩ := hi.cache.imported j l hh
    exact ⟨u, hw, hi, .refl _, hr, .refl _ _⟩
  | none =>
    simp only [lift, bind_ok] at hc
    obtain ⟨source, hsource, hc⟩ := bind_eq_ok hc
    have hsource : (Spec.arenaData self.t.u.levels)[j.val]? = some source := by
      have hr := Levels.arena_get hsource hi.termStore.choose_spec.1.levels.storage
      simpa only [U32.cast_Usize_val_eq] using hr
    obtain ⟨c, hread, hw⟩ := hi.world.levelsComplete j source hsource
    rw [← hi.world.nameKeys] at hread
    obtain ⟨source', hsource', hnode⟩ := Levels.levelReads_node hread
    rw [hsource] at hsource'
    cases hsource'
    obtain ⟨⟨middle, node⟩, hb, hc⟩ := bind_eq_ok hc
    have built : Inv W G Δ names middle ∧
        EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names middle) ∧
        (∃ c', Levels.NodeReads names middle.s.u.levels node c' ∧
          (fun φ => ConLeche.Level.eval φ c) = (fun φ => ConLeche.Level.eval φ c')) ∧
        LocalFootprint 0 self middle := by
      cases hnode with
      | zero =>
        cases Result.ok_injective hb
        exact ⟨hi, .refl _, ⟨.zero, .zero, rfl⟩, .refl _ _⟩
      | param hn =>
        cases Result.ok_injective hb
        exact ⟨hi, .refl _, ⟨_, .param hn, rfl⟩, .refl _ _⟩
      | succ ha =>
        obtain ⟨⟨a, en1⟩, hca, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        obtain ⟨u, hu, hi1, hx1, hr1, hf1⟩ := ih _ _ _ _ hca W G Δ names hi
        have hua := hi.world.level_of_read ha
        rw [hua] at hu
        cases hu
        obtain ⟨ca, hca, heqa⟩ := hr1
        refine ⟨hi1, hx1, ⟨.succ ca, .succ hca, ?_⟩, hf1⟩
        funext φ
        exact congrArg (fun n => n + 1) (congrFun heqa φ)
      | max ha hb' =>
        obtain ⟨⟨a, en1⟩, hca, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨b, en2⟩, hcb, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        obtain ⟨u, hu, hi1, hx1, hr1, hf1⟩ := ih _ _ _ _ hca W G Δ names hi
        obtain ⟨v, hv, hi2, hx2, hr2, hf2⟩ := ih _ _ _ _ hcb W G Δ names hi1
        rw [hi.world.level_of_read ha] at hu
        rw [hi.world.level_of_read hb'] at hv
        cases hu
        cases hv
        obtain ⟨ca, hca, heqa⟩ := hx2.lvl hr1
        obtain ⟨cb, hcb, heqb⟩ := hr2
        refine ⟨hi2, hx1.trans hx2, ⟨.max ca cb, .max hca hcb, ?_⟩, hf1.trans hf2⟩
        funext φ
        exact congrArg₂ Nat.max (congrFun heqa φ) (congrFun heqb φ)
      | imax ha hb' =>
        obtain ⟨⟨a, en1⟩, hca, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨b, en2⟩, hcb, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        obtain ⟨u, hu, hi1, hx1, hr1, hf1⟩ := ih _ _ _ _ hca W G Δ names hi
        obtain ⟨v, hv, hi2, hx2, hr2, hf2⟩ := ih _ _ _ _ hcb W G Δ names hi1
        rw [hi.world.level_of_read ha] at hu
        rw [hi.world.level_of_read hb'] at hv
        cases hu
        cases hv
        obtain ⟨ca, hca, heqa⟩ := hx2.lvl hr1
        obtain ⟨cb, hcb, heqb⟩ := hr2
        refine ⟨hi2, hx1.trans hx2, ⟨.imax ca cb, .imax hca hcb, ?_⟩, hf1.trans hf2⟩
        funext φ
        simp only [ConLeche.Level.eval, ← congrFun heqa φ, ← congrFun heqb φ]
    obtain ⟨hi0, hx0, ⟨c', hn, heq⟩, hf0⟩ := built
    obtain ⟨⟨r, levels⟩, hlevel, hc⟩ := bind_eq_ok hc
    have hlevels := Levels.level_spec hi0.store.universes.storage hn hlevel
    have hwf := Levels.level_wf hi0.store.universes hn hlevel
    have hi1 := hi0.levelStore levels middle.s.lists middle.s.list_ids middle.s.level_eqs
      hlevels.1 hwf (fun _ _ h => h) hi0.cache.listIds
      (hi0.cache.levelEqs.mono hlevels.1) hi0.store.bounds.lists
    have hx1 := StoreExtends.levelStore (Rd.ofEngine names middle) levels middle.s.lists
      middle.s.list_ids middle.s.level_eqs hlevels.1 (fun _ _ h => h)
    have hr : (Rd.ofEngine names {middle with s := {middle.s with u := levels}}).LvlReads r
        (fun φ => ConLeche.Level.eval φ c) := ⟨c', hlevels.2, heq⟩
    obtain ⟨base, hbase, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      have hx2 := imported_store_extends (Rd.ofEngine names {middle with s := {middle.s with u := levels}}) ids.2
      exact ⟨_, hw, imported_insert hi1 hw hr hins, hx0.trans ((hx1.issued (G := G) (G' := G)).trans hx2.issued), hr,
        hf0.trans (.of_eq rfl)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      exact ⟨_, hw, hi1, hx0.trans hx1.issued, hr, hf0.trans (.of_eq rfl)⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- Typing imports every successful source level into the same frame and ghost. -/
theorem importLevel_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    ImportLevelBT W names := by
  intro self j l en G Δ hc hi
  obtain ⟨u, hw, hi', hx, hr, _⟩ := importLevel_inv self j l en hc W G Δ names hi
  exact ⟨u, hw, hi', hx, hr⟩

/-- Evaluation imports source sort levels without creating locals. -/
theorem NeedsBE.importLevel_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.ImportLevelSpec W names := by
  intro self j l en hc G Δ e hi _
  obtain ⟨u, hw, hi', hx, hr, hf⟩ := importLevel_inv self j l en hc W G Δ names hi
  exact ⟨⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ h => by cases h; exact ⟨u, hw, hr⟩⟩, hf⟩

end Kernel.Proof.Nbe
