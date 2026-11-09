import Proof.Nbe.LevelSupport
import Proof.Nbe.ImportLevelPrimitiveBE
import Proof.Nbe.ListPrimitiveBE
import Proof.Nbe.NeedsBE
import Proof.Nbe.NeedsBT
import Proof.Nbe.PrefixSupportBE
import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating only the constant-universe cache preserves every store reading. -/
theorem constLists_store_extends (R : Rd)
    (const_lists : std.collections.hash.map.HashMap U32 nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with const_lists := const_lists }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the constant-universe cache with justified entries preserves all cache evidence. -/
theorem CacheOK.setConstLists {W G} {R : Rd}
    (const_lists : std.collections.hash.map.HashMap U32 nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hconstLists : ∀ e l, Model.FiniteMap.lookup const_lists.contents e = some l →
      ∃ n tus us, W.node e = some (.Const n tus) ∧ W.args tus = some us ∧ R.LvlsReads l us) :
    CacheOK W G ⟨R.names, { R.s with const_lists := const_lists }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with const_lists := const_lists }, R.environment⟩
  have hx : StoreExtends R R' := constLists_store_extends R const_lists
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
    obtain ⟨u, hu, hr⟩ := h.imported l r hl
    exact ⟨u, hu, hx.lvl hr⟩
  constLists := fun e l hl => by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := hconstLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing the constant-universe cache with justified entries preserves the engine invariant. -/
theorem Inv.setConstLists {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (const_lists : std.collections.hash.map.HashMap U32 nbe.List rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hconstLists : ∀ e l, Model.FiniteMap.lookup const_lists.contents e = some l →
      ∃ n tus us, W.node e = some (.Const n tus) ∧ W.args tus = some us ∧
        (Rd.ofEngine names en).LvlsReads l us) :
    Inv W G Δ names { en with s := { en.s with const_lists := const_lists } } := by
  have hx := constLists_store_extends (Rd.ofEngine names en) const_lists
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setConstLists const_lists hconstLists,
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

/-- The small level vector appends exactly the requested universe handle. -/
theorem smallLevel_push {xs ys : smallvec.SmallVec (Array U32 4#usize) U32} {x}
    (h : smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray U32) xs x = ok ys) :
    ys.data.val = xs.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨data, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push hd

/-- Constant universe construction imports every remaining source level. -/
theorem constLevels_loop_inv : ∀ iter self acc after result,
    nbe.Engine.const_levels_loop iter self acc = ok (after, result) → ∀ W G Δ names done,
    Inv W G Δ names self → List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) acc.data.val done →
    ∃ us, (iter.slice.val.drop iter.i).mapM W.level = some us ∧ Inv W G Δ names after ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names after) ∧
      List.Forall₂ (Rd.LvlReads (Rd.ofEngine names after)) result.data.val (done ++ us) ∧
      LocalFootprint 0 self after := by
  partial_induct nbe.Engine.const_levels_loop
  intro recurse ih iter self acc after result hc W G Δ names done hi hdone
  dsimp only at hc
  unfold core.slice.iter.IteratorSliceIter.next at hc
  split at hc
  · rename_i hbound
    have hbound' : iter.i < iter.slice.val.length := by simpa using hbound
    simp only [bind_ok] at hc
    obtain ⟨⟨r, en1⟩, hs, hc⟩ := bind_eq_ok hc
    obtain ⟨acc1, ha, hc⟩ := bind_eq_ok hc
    obtain ⟨u, hu, hi1, hx1, hr, hf1⟩ := importLevel_inv _ _ _ _ hs W G Δ names hi
    have hdone1 : List.Forall₂ (Rd.LvlReads (Rd.ofEngine names en1)) acc1.data.val (done ++ [u]) := by
      rw [smallLevel_push ha]
      exact List.rel_append (hdone.imp fun _ _ h => hx1.lvl h) (.cons hr .nil)
    obtain ⟨us, hus, hi2, hx2, hres, hf2⟩ := ih _ _ _ _ _ hc W G Δ names _ hi1 hdone1
    refine ⟨u :: us, ?_, hi2, hx1.trans hx2, ?_, hf1.trans hf2⟩
    · change W.level iter.slice.val[iter.i] = some u at hu
      rw [List.drop_eq_getElem_cons hbound', List.mapM_cons, hu]
      change (do let us ← (iter.slice.val.drop (iter.i + 1)).mapM W.level; pure (u :: us)) = some (u :: us)
      rw [hus]
      rfl
    · simpa only [List.append_assoc, List.singleton_append] using hres
  · simp only [bind_ok] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have hbound' : iter.slice.val.length ≤ iter.i := by scalar_tac
    exact ⟨[], by rw [List.drop_eq_nil_iff.mpr hbound']; rfl, hi, .refl _,
      by simpa only [List.append_nil] using hdone, .refl _ _⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- The source universe-argument reader copies the constant node's level handles. -/
theorem universeArgs_ids {W G Δ names self view e n tus args}
    (hi : Inv W G Δ names self) (hv : nbe.Engine.view self = ok view)
    (hn : W.node e = some (.Const n tus))
    (hc : nbe.View.universe_args view e = ok args) : args.data.val = Spec.universeIds tus := by
  unfold nbe.View.universe_args at hc
  obtain ⟨node, hnode, hc⟩ := bind_eq_ok hc
  have hworld := hi.world.terms view e node hv hnode
  rw [hn] at hworld
  cases Option.some.inj hworld
  simp only [expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref] at hc
  cases tus with
  | none =>
    simp only [expr_ast.universe_args.UniverseArgs.as_slice, bind_ok, smallvec.SmallVec.from_slice] at hc
    cases Result.ok_injective hc
    rfl
  | some xs =>
    simp only [expr_ast.universe_args.UniverseArgs.as_slice, lift, bind_ok,
      alloc.vec.Vec.as_slice, smallvec.SmallVec.from_slice] at hc
    cases Result.ok_injective hc
    rfl

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- The constant-universe cache records its frozen source node and level list. -/
theorem constLevels_insert {W G Δ names self e n tus l us ids}
    (hi : Inv W G Δ names self) (hn : W.node e = some (.Const n tus))
    (ha : W.args tus = some us) (hr : (Rd.ofEngine names self).LvlsReads l us)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher self.s.const_lists e l = ok ids) :
    Inv W G Δ names {self with s := {self.s with const_lists := ids.2}} := by
  apply hi.setConstLists ids.2
  intro e' l' ht
  rw [Terms.map_insert_contents Terms.u32_eq_spec hins] at ht
  by_cases he : e' = e
  · subst e'
    rw [Model.FiniteMap.lookup_put_same] at ht
    cases ht
    exact ⟨n, tus, us, hn, ha, hr⟩
  · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
    exact hi.cache.constLists e' l' ht

/-- Importing a constant's universe arguments preserves its exact frame and ghost. -/
theorem constLevels_inv {W G Δ names self e n tus l en}
    (hi : Inv W G Δ names self) (hn : W.node e = some (.Const n tus))
    (hc : nbe.Engine.const_levels self e = ok (l, en)) :
    ∃ us, W.args tus = some us ∧ Inv W G Δ names en ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlsReads l us ∧ LocalFootprint 0 self en := by
  unfold nbe.Engine.const_levels at hc
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  rw [Terms.map_get_lookup Terms.u32_eq_spec self.s.const_lists e] at hh
  have hh := Result.ok_injective hh
  cases hit with
  | some found =>
    cases Result.ok_injective hc
    obtain ⟨n', tus', us, hn', ha, hr⟩ := hi.cache.constLists e l hh
    rw [hn] at hn'
    cases Option.some.inj hn'
    exact ⟨us, ha, hi, .refl _, hr, .refl _ _⟩
  | none =>
    obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
    obtain ⟨args, hargs, hc⟩ := bind_eq_ok hc
    have hids := universeArgs_ids hi hv hn hargs
    simp only [smallvec.SmallVec.len, smallvec.SmallVec.with_capacity,
      SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter,
      core.slice.Slice.iter, bind_ok] at hc
    obtain ⟨⟨middle, levels⟩, hloop, hc⟩ := bind_eq_ok hc
    obtain ⟨us, ha, hi0, hx0, hlevels, hf0⟩ := constLevels_loop_inv _ _ _ _ _ hloop W G Δ names [] hi .nil
    have ha : W.args tus = some us := by
      change (Spec.universeIds tus).mapM W.level = some us
      simp only [List.drop_zero] at ha
      change args.data.val.mapM W.level = some us at ha
      simpa only [hids] using ha
    simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at hc
    obtain ⟨⟨r, en1⟩, hlist, hc⟩ := bind_eq_ok hc
    obtain ⟨hi1, hx1, hr, hf1⟩ := levelList_inv W names _ _ _ _ hlist G Δ us hi0 hlevels
    simp only [lift, bind_ok] at hc
    obtain ⟨storage, hstorage, hc⟩ := bind_eq_ok hc
    obtain ⟨base, hbase, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      have hx2 := constLists_store_extends (Rd.ofEngine names en1) ids.2
      exact ⟨us, ha, constLevels_insert hi1 hn ha hr hins, hx0.trans (hx1.trans hx2.issued),
        hx2.lvls hr, hf0.trans (hf1.trans (.of_eq rfl))⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      exact ⟨us, ha, hi1, hx0.trans hx1, hr, hf0.trans hf1⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- Typing imports a constant's universes in the same checking frame. -/
theorem constLevels_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    ConstLevelsBT W names := by
  intro self e n tus l en G Δ hc hi hn
  obtain ⟨us, ha, hi', hx, hr, _⟩ := constLevels_inv hi hn hc
  exact ⟨us, ha, hi', hx, hr⟩

/-- Evaluation imports the constant's universe list and preserves the local table. -/
theorem NeedsBE.constLevels_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.ConstLevelsSpec W names := by
  intro self e l en hc G Δ n tus hi hn
  obtain ⟨us, ha, hi', hx, hr, hf⟩ := constLevels_inv hi hn hc
  exact ⟨⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ h => by cases h; exact ⟨us, ha, hr⟩⟩, hf⟩

end Kernel.Proof.Nbe
