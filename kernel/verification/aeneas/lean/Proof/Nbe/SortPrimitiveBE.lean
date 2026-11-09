import Proof.Nbe.AllocationBE
import Proof.Nbe.NeedsBE
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- Updating only the sort interner preserves every store reading. -/
theorem sorts_store_extends (R : Rd)
    (sorts : std.collections.hash.map.HashMap U32 nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with sorts }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the sort interner with justified entries preserves all cache evidence. -/
theorem CacheOK.setSorts {W G} {R : Rd}
    (sorts : std.collections.hash.map.HashMap U32 nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hsorts : ∀ l v, Kernel.Model.FiniteMap.lookup sorts.contents l = some v →
      ∃ u, R.LvlReads l u ∧ ReadsVal R v (.sort u) ∧ G.handles.val v = .independent) :
    CacheOK W G ⟨R.names, { R.s with sorts }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with sorts }, R.environment⟩
  have hx : StoreExtends R R' := sorts_store_extends R sorts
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
    obtain ⟨u, hu, hv, hi⟩ := hsorts l v hl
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a sort interner with justified entries preserves the engine invariant. -/
theorem Inv.setSorts {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (sorts : std.collections.hash.map.HashMap U32 nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hsorts : ∀ l v, Kernel.Model.FiniteMap.lookup sorts.contents l = some v →
      ∃ u, (Rd.ofEngine names en).LvlReads l u ∧ ReadsVal (Rd.ofEngine names en) v (.sort u) ∧
        G.handles.val v = .independent) :
    Inv W G Δ names { en with s := { en.s with sorts } } := by
  have hx := sorts_store_extends (Rd.ofEngine names en) sorts
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setSorts sorts hsorts,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩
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


/-- Sort interning preserves the invariant, the requested level and all term-local lookups. -/
theorem NeedsBE.sort_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.SortSpec W names := by
  intro self l v en hc G Δ u hi hu
  unfold nbe.Engine.sort at hc
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  cases hit with
  | some found =>
    rw [Terms.map_get_lookup Terms.u32_eq_spec self.s.sorts l] at hh
    have hm := Result.ok_injective hh
    cases Result.ok_injective hc
    obtain ⟨u', hu', hv, ho⟩ := hi.cache.sorts l v hm
    have he := hu'.functional hu
    subst u'
    exact ⟨⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h; exact ⟨hv, ho⟩⟩,
      .refl _ _⟩
  | none =>
    obtain ⟨⟨w, en1⟩, hp, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨_, sorts⟩, hins, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    obtain ⟨hi1, hg1, hx1, hv⟩ := hi.push hp .independent trivial
      (by intros; contradiction) trivial (by intros; contradiction)
      (by intros; contradiction) trivial
    have hu1 := hx1.lvl hu
    have hr : ReadsVal (Rd.ofEngine names en1) v (.sort u) := .sort hv hu1
    have ho : (G.withVal v .independent).handles.val v = .independent := by
      simp [Ghost.withVal]
    have hs : ∀ l' w, Model.FiniteMap.lookup sorts.contents l' = some w →
        ∃ u', (Rd.ofEngine names en1).LvlReads l' u' ∧
          ReadsVal (Rd.ofEngine names en1) w (.sort u') ∧
          (G.withVal v .independent).handles.val w = .independent := by
      intro l' w hw
      rw [Terms.map_insert_contents Terms.u32_eq_spec hins] at hw
      by_cases he : l' = l
      · subst l'
        rw [Model.FiniteMap.lookup_put_same] at hw
        cases hw
        exact ⟨u, hu1, hr, ho⟩
      · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at hw
        exact hi1.cache.sorts l' w hw
    have hx2 := sorts_store_extends (Rd.ofEngine names en1) sorts
    refine ⟨⟨G.withVal v .independent, Δ, hg1, .refl _, hi1.setSorts sorts hs,
      (hx1.issued (EvaluatorIssuance.push (G := G) (o := .independent) hp (by intro c equal; cases equal))).trans hx2.issued, fun _ h => by cases h; exact ⟨hr.mono hx2, ho⟩⟩, ?_⟩
    obtain ⟨_, _, _, he⟩ := push_structure hp
    intro c i ty value ht
    change Model.FiniteMap.lookup en1.s.local_ids.contents _ = _
    rw [he]

end Kernel.Proof.Nbe
