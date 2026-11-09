import Proof.Nbe.LevelSupport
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

/-- Updating only the universe-substitution cache preserves every store reading. -/
theorem substLevels_store_extends (R : Rd)
    (subst_levels : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with subst_levels := subst_levels }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the universe-substitution cache with justified entries preserves all cache evidence. -/
theorem CacheOK.setSubstLevels {W G} {R : Rd}
    (subst_levels : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hsubstLevels : ∀ s l r, Model.FiniteMap.lookup subst_levels.contents (s, l) = some r →
      ∃ f u, R.SubstReads s f ∧ R.LvlReads l u ∧ R.LvlReads r (fun φ => u (f φ))) :
    CacheOK W G ⟨R.names, { R.s with subst_levels := subst_levels }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with subst_levels := subst_levels }, R.environment⟩
  have hx : StoreExtends R R' := substLevels_store_extends R subst_levels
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
    obtain ⟨f, u, hf, hu, hr⟩ := hsubstLevels s l r hl
    exact ⟨f, u, hx.subst hf, hx.lvl hu, hx.lvl hr⟩
  substLists := fun s l r hl => by
    obtain ⟨f, us, hf, hus, hr⟩ := h.substLists s l r hl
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

/-- Replacing the universe-substitution cache with justified entries preserves the engine invariant. -/
theorem Inv.setSubstLevels {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (subst_levels : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hsubstLevels : ∀ s l r, Model.FiniteMap.lookup subst_levels.contents (s, l) = some r →
      ∃ f u, (Rd.ofEngine names en).SubstReads s f ∧ (Rd.ofEngine names en).LvlReads l u ∧
        (Rd.ofEngine names en).LvlReads r (fun φ => u (f φ))) :
    Inv W G Δ names { en with s := { en.s with subst_levels := subst_levels } } := by
  have hx := substLevels_store_extends (Rd.ofEngine names en) subst_levels
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setSubstLevels subst_levels hsubstLevels,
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

/-- Pair keys use ordinary equality of their two universe handles. -/
theorem u32Pair_eq_spec : Model.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq]
  split <;> simp_all

/-- Levelwise semantic readings have a list of syntactic universe witnesses. -/
theorem lvlReads_list {R ls us} (h : List.Forall₂ (Rd.LvlReads R) ls us) :
    ∃ cs, List.Forall₂ (Spec.LevelReads R.names R.s.u.levels) ls cs ∧
      us = cs.map (fun c φ => ConLeche.Level.eval φ c) := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons h _ ih =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨cs, hcs, rfl⟩ := ih
    exact ⟨c :: cs, .cons hc hcs, rfl⟩

/-- Slice cloning preserves the stored level identities. -/
theorem slice_to_vec_u32 {s : Slice U32} {v : alloc.vec.Vec U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = ok v) : v.val = s.val := by
  have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s (fun _ _ => rfl)
  rw [h] at hs
  simp only [WP.spec_ok] at hs
  exact congrArg Slice.val hs.symm

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- A substituted level cache records the environment's represented assignment. -/
theorem substLevel_insert {W G Δ names self s l r f u ids}
    (hi : Inv W G Δ names self)
    (hs : (Rd.ofEngine names self).SubstReads s f)
    (hl : (Rd.ofEngine names self).LvlReads l u)
    (hr : (Rd.ofEngine names self).LvlReads r (fun φ => u (f φ)))
    (hins : std.collections.hash.map.HashMap.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      self.s.subst_levels (s, l) r = ok ids) :
    Inv W G Δ names {self with s := {self.s with subst_levels := ids.2}} ∧
      StoreExtends (Rd.ofEngine names self)
        (Rd.ofEngine names {self with s := {self.s with subst_levels := ids.2}}) ∧
      (Rd.ofEngine names {self with s := {self.s with subst_levels := ids.2}}).LvlReads r
        (fun φ => u (f φ)) := by
  have hids : ∀ s' l' r', Model.FiniteMap.lookup ids.2.contents (s', l') = some r' →
      ∃ f u, (Rd.ofEngine names self).SubstReads s' f ∧
        (Rd.ofEngine names self).LvlReads l' u ∧
        (Rd.ofEngine names self).LvlReads r' (fun φ => u (f φ)) := by
    intro s' l' r' ht
    rw [Terms.map_insert_contents u32Pair_eq_spec hins] at ht
    by_cases he : (s', l') = (s, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [Model.FiniteMap.lookup_put_same] at ht
      cases ht
      exact ⟨f, u, hs, hl, hr⟩
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
      exact hi.cache.substLevels s' l' r' ht
  exact ⟨hi.setSubstLevels ids.2 hids, substLevels_store_extends _ _, hr⟩

/-- Universe substitution preserves the same frame and ghost, and creates no locals. -/
theorem substLevel_inv {W G Δ names self env l r en σ u}
    (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (hl : (Rd.ofEngine names self).LvlReads l u)
    (hc : nbe.Engine.subst_level self env l = ok (r, en)) :
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlReads r (u.under σ) ∧ LocalFootprint 0 self en := by
  unfold nbe.Engine.subst_level at hc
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
      have hsSaved := hs
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (h hnone)
    have hue : u.under σ = u := by
      funext φ
      change u (σ.subst φ) = u φ
      rw [hid]
      rfl
    exact ⟨hi, .refl _, hue.symm ▸ hl, .refl _ _⟩
  · rename_i hsome
    obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
    rw [Terms.map_get_lookup u32Pair_eq_spec self.s.subst_levels (node.subst, l)] at hh
    have hh := Result.ok_injective hh
    cases hit with
    | some found =>
      cases Result.ok_injective hc
      obtain ⟨f, v, hf, hv, hr⟩ := hi.cache.substLevels node.subst l r hh
      have hfeq := Rd.SubstReads.functional hs hf
      have hueq := Rd.LvlReads.functional hl hv
      subst f
      subst v
      exact ⟨hi, .refl _, hr, .refl _ _⟩
    | none =>
      obtain ⟨sb, hsb, hc⟩ := bind_eq_ok hc
      have hsb := vec_index hsb
      rw [U32.cast_Usize_val_eq] at hsb
      dsimp +instances only [alloc.sync.Arc.clone] at hc
      obtain ⟨view, hview, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hview
      obtain ⟨args, hargs, hc⟩ := bind_eq_ok hc
      obtain ⟨levels, hlevels, hc⟩ := bind_eq_ok hc
      have hcopy := slice_to_vec_u32 hlevels
      have hsSaved := hs
      rcases hs with ⟨hnone, _⟩ | ⟨_, sb', ps, us, hsb', hps, hus, hsubst⟩
      · exact False.elim (hsome hnone)
      · rw [hsb] at hsb'
        cases hsb'
        have hargsRead := view_levels_spec hus hargs
        have hlevelsRead : List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) levels.val us := by
          rw [hcopy]
          exact hargsRead
        by_cases hlen : Slice.len (alloc.sync.Arc.deref sb.params) = alloc.vec.Vec.len levels
        · rw [ite_eq_left hlen] at hc
          have hlen' : ps.length = us.length := by
            have hraw := congrArg UScalar.val hlen
            change (alloc.sync.Arc.deref sb.params).val.length = levels.val.length at hraw
            rw [hps.length_eq, hlevelsRead.length_eq] at hraw
            exact hraw
          obtain ⟨cu, hcu, rfl⟩ := hl
          obtain ⟨cs, hcs, rfl⟩ := lvlReads_list hlevelsRead
          have hcs' : List.Forall₂ (Spec.LevelReads names self.s.u.levels)
              (alloc.vec.Vec.deref levels).val cs := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using hcs
          have hf : σ.subst = substOf ps (cs.map (fun c φ => ConLeche.Level.eval φ c)) := by
            simpa only [hlen', ite_true] using hsubst
          obtain ⟨⟨r', levels'⟩, hcall, hc⟩ := bind_eq_ok hc
          obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
          have hinj : Levels.NamesInjective names := by
            rw [hi.world.nameKeys]
            intro p q n m hp hq heq
            exact hi.world.installer.choose_spec.lookup.names p q _ ⟨n, hp, rfl⟩ ⟨m, hq, heq⟩
          obtain ⟨hw, hx, _⟩ := Levels.subst_level_spec (args := alloc.vec.Vec.deref levels) hinj hi.store.universes hcu hps hcs' hcall
          obtain ⟨cv, hcv, hv⟩ := Levels.subst_level_eval (args := alloc.vec.Vec.deref levels) hinj hi.store.universes hcu hps hcs' hcall
          have hx0 := StoreExtends.levelStore (Rd.ofEngine names self) levels' self.s.lists
            self.s.list_ids self.s.level_eqs hx (fun _ _ h => h)
          have hi0 := hi.levelStore levels' self.s.lists self.s.list_ids self.s.level_eqs hx hw
            (fun _ _ h => h) hi.cache.listIds (hi.cache.levelEqs.mono hx) hi.store.bounds.lists
          have hr : (Rd.ofEngine names {self with s := {self.s with u := levels'}}).LvlReads r'
              (Lvl.under σ (fun φ => ConLeche.Level.eval φ cu)) := by
            refine ⟨cv, hcv, ?_⟩
            symm
            funext φ
            change ConLeche.Level.eval φ cv = ConLeche.Level.eval (σ.subst φ) cu
            rw [hv, ← substOf_eval, ← hf]
          have hs0 : (Rd.ofEngine names {self with s := {self.s with u := levels'}}).SubstReads
              node.subst σ.subst := hx0.subst hsSaved
          obtain ⟨hi1, hx1, hr1⟩ := substLevel_insert hi0 hs0 (hx0.lvl ⟨cu, hcu, rfl⟩) hr hins
          exact ⟨hi1, (hx0.trans hx1).issued, hr1, .of_eq rfl⟩
        · rw [ite_eq_right hlen] at hc
          have hlen' : ps.length ≠ us.length := by
            intro heq
            apply hlen
            apply UScalar.eq_of_val_eq
            change (alloc.sync.Arc.deref sb.params).val.length = levels.val.length
            rw [hps.length_eq, hlevelsRead.length_eq, heq]
          have hf : σ.subst = id := by simpa only [hlen', ite_false] using hsubst
          have hr : (Rd.ofEngine names self).LvlReads l (u.under σ) := by
            have hu : u.under σ = u := by
              funext φ
              change u (σ.subst φ) = u φ
              rw [hf]
              rfl
            rw [hu]
            exact hl
          obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
          obtain ⟨hi1, hx1, hr1⟩ := substLevel_insert hi hsSaved hl hr hins
          exact ⟨hi1, hx1.issued, hr1, .of_eq rfl⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- Typing uses the fixed-frame universe-substitution theorem. -/
theorem substLevel_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    SubstLevelBT W names := by
  intro self env l r en G Δ σ u hc hi he hl
  obtain ⟨hi', hx, hr, _⟩ := substLevel_inv hi he hl hc
  exact ⟨hi', hx, hr⟩

/-- Evaluation uses universe substitution and its empty local footprint. -/
theorem NeedsBE.substLevel_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.SubstLevelSpec W names := by
  intro self env l r en hc G Δ σ u hi he hl
  obtain ⟨hi', hx, hr, hf⟩ := substLevel_inv hi he hl hc
  exact ⟨⟨G, Δ, .refl _ _, .refl _, hi', hx, fun _ h => by cases h; exact hr⟩, hf⟩

end Kernel.Proof.Nbe
