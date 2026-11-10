import Proof.Nbe.SubstLevelPrimitiveBE
import Proof.Nbe.ListPrimitiveBE
import Proof.Nbe.NeedsBE
import Proof.Nbe.NeedsBT
import Proof.Nbe.PrefixSupportBE
import Proof.Levels.Substitution
import Proof.Nbe.ReductionDefinition
import Proof.Terms.Memo
import Proof.Nbe.SemanticReading

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating only the universe-list substitution cache preserves every store reading. -/
theorem substLists_store_extends (R : Rd)
    (subst_lists : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with subst_lists := subst_lists }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the universe-list substitution cache with justified entries preserves all cache evidence. -/
theorem CacheOK.setSubstLists {W G} {R : Rd}
    (subst_lists : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hsubstLists : ∀ s l r, Model.FiniteMap.lookup subst_lists.contents (s, l) = some r →
      ∃ f us, R.SubstReads s f ∧ R.LvlsReads l us ∧ R.LvlsReads r (us.map (fun u φ => u (f φ)))) :
    CacheOK W G ⟨R.names, { R.s with subst_lists := subst_lists }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with subst_lists := subst_lists }, R.environment⟩
  have hx : StoreExtends R R' := substLists_store_extends R subst_lists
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
    obtain ⟨f, us, hf, hus, hr⟩ := hsubstLists s l r hl
    exact ⟨f, us, hx.subst hf, hx.lvls hus, hx.lvls hr⟩
  imported := fun l r hl => by
    obtain ⟨u, hu, hr⟩ := h.imported l r hl
    exact ⟨u, hu, hx.lvl hr⟩
  constLists := fun e l hl => by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing the universe-list substitution cache with justified entries preserves the engine invariant. -/
theorem Inv.setSubstLists {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (subst_lists : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hsubstLists : ∀ s l r, Model.FiniteMap.lookup subst_lists.contents (s, l) = some r →
      ∃ f us, (Rd.ofEngine names en).SubstReads s f ∧ (Rd.ofEngine names en).LvlsReads l us ∧
        (Rd.ofEngine names en).LvlsReads r (us.map (fun u φ => u (f φ)))) :
    Inv W G Δ names { en with s := { en.s with subst_lists := subst_lists } } := by
  have hx := substLists_store_extends (Rd.ofEngine names en) subst_lists
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, hx.lvls h.store.emptyLevels, h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setSubstLists subst_lists hsubstLists,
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




/-- List substitution visits each remaining universe and preserves the exact frame. -/
theorem substList_loop_inv : ∀ env, ∀ iter self acc after result,
    nbe.Engine.subst_list_loop iter self env acc = ok (after, result) →
    ∀ W G Δ names σ done us, Inv W G Δ names self →
    EnvRep (Rd.ofEngine names self) env σ →
    List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) (iter.slice.val.drop iter.i) us →
    List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) acc.val done →
    Inv W G Δ names after ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names after) ∧
      List.Forall₂ (Rd.LvlReads (Rd.ofEngine names after)) result.val
        (done ++ us.map (·.under σ)) ∧ LocalFootprint 0 self after := by
  intro env
  partial_induct nbe.Engine.subst_list_loop
  intro recurse ih iter self acc after result hc W G Δ names σ done us hi he hus hdone
  dsimp only at hc
  unfold core.slice.iter.IteratorSliceIter.next at hc
  split at hc
  · rename_i hbound
    have hb : iter.i < iter.slice.val.length := by simpa using hbound
    rw [List.drop_eq_getElem_cons hb] at hus
    cases hus with
    | @cons l u ls us hu hus =>
      simp only [bind_ok] at hc
      obtain ⟨⟨r, en1⟩, hs, hc⟩ := bind_eq_ok hc
      obtain ⟨acc1, ha, hc⟩ := bind_eq_ok hc
      obtain ⟨hi1, hx1, hr, hf1⟩ := substLevel_inv hi he hu hs
      have hd1 : List.Forall₂ (Rd.LvlReads (Rd.ofEngine names en1)) acc1.val
          (done ++ [u.under σ]) := by
        rw [vec_push ha]
        exact List.rel_append (hdone.imp fun _ _ h => hx1.lvl h) (.cons hr .nil)
      obtain ⟨hi2, hx2, hres, hf2⟩ := ih _ _ _ _ _ hc W G Δ names σ _ _ hi1
        (he.mono hx1) (hus.imp fun _ _ h => hx1.lvl h) hd1
      exact ⟨hi2, hx1.trans hx2, by simpa [List.map_cons, List.append_assoc] using hres,
        hf1.trans hf2⟩
  · simp only [bind_ok] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have hb : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr hb] at hus
    cases hus
    exact ⟨hi, .refl _, by simpa using hdone, .refl _ _⟩

/-- Pair keys compare substitution and level-list handles by equality. -/
theorem substListPair_eq_spec : Model.EqSpec
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq) := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq,
    nbe.List.Insts.CoreCmpPartialEqList.eq]
  split <;> simp_all

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- List-substitution cache insertion preserves its represented assignment. -/
theorem substList_insert {W G Δ names self s l r f us ids}
    (hi : Inv W G Δ names self)
    (hs : (Rd.ofEngine names self).SubstReads s f)
    (hl : (Rd.ofEngine names self).LvlsReads l us)
    (hr : (Rd.ofEngine names self).LvlsReads r (us.map (fun u φ => u (f φ))))
    (hins : std.collections.hash.map.HashMap.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      self.s.subst_lists (s, l) r = ok ids) :
    Inv W G Δ names {self with s := {self.s with subst_lists := ids.2}} := by
  apply hi.setSubstLists ids.2
  intro s' l' r' ht
  rw [Terms.map_insert_contents substListPair_eq_spec hins] at ht
  by_cases he : (s', l') = (s, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Model.FiniteMap.lookup_put_same] at ht
    cases ht
    exact ⟨f, us, hs, hl, hr⟩
  · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
    exact hi.cache.substLists s' l' r' ht

/-- List substitution preserves the exact frame, ghost and local table. -/
theorem substList_inv {W G Δ names self env l r en σ us}
    (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (hl : (Rd.ofEngine names self).LvlsReads l us)
    (hc : nbe.Engine.subst_list self env l = ok (r, en)) :
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlsReads r (us.map (·.under σ)) ∧ LocalFootprint 0 self en := by
  unfold nbe.Engine.subst_list at hc
  simp only [lift, bind_ok] at hc
  obtain ⟨node, hn, hc⟩ := bind_eq_ok hc
  have hn := vec_index hn
  rw [U32.cast_Usize_val_eq] at hn
  obtain ⟨n, hnode, hs, _⟩ := he.node
  have hnode' : n = ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
    change Option.map _ self.s.envs.val[env.val]? = some n at hnode
    rw [hn] at hnode
    exact (Option.some.inj hnode).symm
  subst n
  split at hc
  · rename_i hnone
    cases Result.ok_injective hc
    have hid : σ.subst = id := by
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (h hnone).elim
    have hue : us.map (·.under σ) = us := by
      calc
        us.map (·.under σ) = us.map id := List.map_congr_left (fun u _ => by
          funext φ
          change u (σ.subst φ) = u φ
          rw [hid]; rfl)
        _ = us := List.map_id us
    exact ⟨hi, .refl _, hue.symm ▸ hl, .refl _ _⟩
  · split at hc
    · rename_i hz'
      cases Result.ok_injective hc
      subst l
      have hu := Rd.LvlsReads.functional hl hi.store.emptyLevels
      subst us
      exact ⟨hi, .refl _, hl, .refl _ _⟩
    · obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
      rw [Terms.map_get_lookup substListPair_eq_spec self.s.subst_lists (node.subst, l)] at hh
      have hh := Result.ok_injective hh
      cases hit with
      | some found =>
        cases Result.ok_injective hc
        obtain ⟨f, vs, hf, hv, hr⟩ := hi.cache.substLists node.subst l r hh
        have hfeq := Rd.SubstReads.functional hs hf
        have hueq := Rd.LvlsReads.functional hl hv
        subst f; subst vs
        exact ⟨hi, .refl _, hr, .refl _ _⟩
      | none =>
        obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hv
        obtain ⟨args, hargs, hc⟩ := bind_eq_ok hc
        obtain ⟨levels, hlevels, hc⟩ := bind_eq_ok hc
        have hcopy := slice_to_vec_u32 hlevels
        have hlevelsRead := view_levels_spec hl hargs
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
          core.slice.Slice.iter, alloc.vec.Vec.with_capacity, bind_ok] at hc
        obtain ⟨⟨middle, substituted⟩, hloop, hc⟩ := bind_eq_ok hc
        have hsrc : List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) levels.val us := by
          simpa only [hcopy] using hlevelsRead
        obtain ⟨hi0, hx0, hsub, hf0⟩ := substList_loop_inv env _ _ _ _ _ hloop
          W G Δ names σ [] us hi he (by simpa [alloc.vec.Vec.val] using hsrc) .nil
        obtain ⟨⟨result, en1⟩, hlist, hc⟩ := bind_eq_ok hc
        obtain ⟨hi1, hx1, hr, hf1⟩ := levelList_inv W names _ _ _ _ hlist G Δ
          (us.map (·.under σ)) hi0 (by simpa [alloc.vec.Vec.deref] using hsub)
        obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
        have hx01 := hx0.trans hx1
        have hi2 := substList_insert hi1 (hx01.subst hs) (hx01.lvls hl) hr hins
        exact ⟨hi2, hx01.trans (substLists_store_extends _ _).issued, hr, hf0.trans hf1⟩

/-- Evaluation uses list substitution and its empty local footprint. -/
theorem NeedsBE.substList_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.SubstListSpec W names := by
  intro self env l r en hc G Δ σ us hi he hl
  obtain ⟨hi', hx, hr, hf⟩ := substList_inv hi he hl hc
  exact ⟨⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ h => by cases h; exact hr⟩, hf⟩

/-- Typing uses the fixed-frame list-substitution theorem. -/
theorem substList_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    SubstListBT W names := by
  intro self env l r en G Δ σ us hc hi he hl
  obtain ⟨hi', hx, hr, _⟩ := substList_inv hi he hl hc
  exact ⟨hi', hx, hr⟩

end Kernel.Proof.Nbe
