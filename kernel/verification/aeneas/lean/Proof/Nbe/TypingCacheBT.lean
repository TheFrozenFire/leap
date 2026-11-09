import Proof.Nbe.MemoPrefixTables
import Proof.Nbe.MemoStoreReads
import Proof.Nbe.TypingSupportBT
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating only the proposition memo preserves every store reading. -/
theorem props_store_extendsBT (R : Rd)
    (props : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with props }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the proposition memo with justified entries preserves all cache evidence. -/
theorem CacheOK.setPropsBT {W G} {R : Rd}
    (props : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hprops : ∀ v b, Kernel.Model.FiniteMap.lookup props.contents v = some b →
      ∃ a, ReadsVal R v a ∧ Evidence W G.locals (G.handles.val v) (.isProp a b)) :
    CacheOK W G ⟨R.names, { R.s with props }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with props }, R.environment⟩
  have hx : StoreExtends R R' := props_store_extendsBT R props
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
    obtain ⟨a, ha, hev⟩ := hprops v b hp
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a proposition memo with justified entries preserves the engine invariant. -/
theorem Inv.setPropsBT {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (props : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hprops : ∀ v b, Kernel.Model.FiniteMap.lookup props.contents v = some b →
      ∃ a, ReadsVal (Rd.ofEngine names en) v a ∧
        Evidence W G.locals (G.handles.val v) (.isProp a b)) :
    Inv W G Δ names { en with s := { en.s with props } } := by
  have hx := props_store_extendsBT (Rd.ofEngine names en) props
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setPropsBT props hprops,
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

/-- Inserting a derived proposition verdict preserves the engine invariant. -/
theorem Inv.insertPropBT {W G Δ names} {en : nbe.Engine} {v b old props a}
    (h : Inv W G Δ names en) (hv : ReadsVal (Rd.ofEngine names en) v a)
    (hev : Evidence W G.locals (G.handles.val v) (.isProp a b))
    (hi : std.collections.hash.map.HashMap.insert nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en.s.props v b = ok (old, props)) :
    Inv W G Δ names { en with s := { en.s with props } } := by
  apply h.setPropsBT props
  intro v' b' hl
  rw [Terms.map_insert_contents value_eq_specBT hi] at hl
  by_cases heq : v' = v
  · subst v'
    rw [Kernel.Model.FiniteMap.lookup_put_same] at hl
    cases Option.some.inj hl
    exact ⟨a, hv, hev⟩
  · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ heq] at hl
    exact h.cache.props v' b' hl

/-- A lawful value-key map lookup agrees with its finite-map lookup. -/
theorem get_valueBT {V : Type} {m : std.collections.hash.map.HashMap nbe.V V
    rustc_hash.FxBuildHasher alloc.alloc.Global} {v out}
    (h : std.collections.hash.map.HashMap.get nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket nbe.V) nbe.V.Insts.CoreHashHash nbe.V.Insts.CoreCmpEq m v = ok out) :
    Kernel.Model.FiniteMap.lookup m.contents v = out := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [show core.borrow.Borrow.Blanket nbe.V = ⟨fun k => ok k⟩ from rfl,
    Kernel.Model.search_identity _ value_eq_specBT] at h
  simpa only [bind_ok, Result.ok.injEq, Kernel.Model.FiniteMap.lookup] using h

/-- Proposition verdicts compose with prior weak-head reduction. -/
theorem Derives.prop_whnfBT {W Δ a b verdict} (hw : WhnfD W Δ a b)
    (hp : Derives W Δ (.isProp b verdict)) : Derives W Δ (.isProp a verdict) := by
  cases hp with
  | propSort hs => exact .propSort (hw.whnf_transBT hs)
  | propPi hs hi hd hpf hdf hinst hbody => exact .propPi (hw.whnf_transBT hs) hi hd hpf hdf hinst hbody
  | propYes hs ht hl he => exact .propYes (hw.whnf_transBT hs) ht hl he
  | propNo hs ht hl he => exact .propNo (hw.whnf_transBT hs) ht hl he

/-- Replacing the type memo with justified entries preserves all cache evidence. -/
theorem CacheOK.setTypesBT {W G} {R : Rd}
    (types : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (htypes : ∀ v t, Kernel.Model.FiniteMap.lookup types.contents v = some t →
      ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
        UsableBy (G.handles.val v) (G.handles.val t) ∧ TypeEvidence W G.locals (G.handles.val v) a τ) :
    CacheOK W G ⟨R.names, { R.s with types }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with types }, R.environment⟩
  have hx : StoreExtends R R' := types_store_extendsBT R types
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := htypes v t ht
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a type memo with justified entries preserves the engine invariant. -/
theorem Inv.setTypesBT {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (types : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (memos : MemoPrefixes W (Rd.ofEngine names {en with s := {en.s with types}}))
    (htypes : ∀ v t, Kernel.Model.FiniteMap.lookup types.contents v = some t →
      ∃ a τ, ReadsVal (Rd.ofEngine names en) v a ∧ ReadsVal (Rd.ofEngine names en) t τ ∧
        ScopedBy a.Below τ ∧ UsableBy (G.handles.val v) (G.handles.val t) ∧
        TypeEvidence W G.locals (G.handles.val v) a τ) :
    Inv W G Δ names { en with s := { en.s with types } } := by
  have hx := types_store_extendsBT (Rd.ofEngine names en) types
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setTypesBT types htypes,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, memos, h.localFresh⟩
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

/-- Inserting a derived value type preserves the engine invariant. -/
theorem Inv.insertTypeBT {W G Δ names} {en : nbe.Engine} {v t old types a τ}
    (h : Inv W G Δ names en) (hv : ReadsVal (Rd.ofEngine names en) v a)
    (ht : ReadsVal (Rd.ofEngine names en) t τ) (hsc : ScopedBy a.Below τ)
    (hu : UsableBy (G.handles.val v) (G.handles.val t))
    (hev : TypeEvidence W G.locals (G.handles.val v) a τ)
    (bound : MemoValuePrefix W (Rd.ofEngine names en) v t)
    (hi : std.collections.hash.map.HashMap.insert nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en.s.types v t = ok (old, types)) :
    Inv W G Δ names { en with s := { en.s with types } } := by
  apply h.setTypesBT types (h.memoPrefixes.insertType bound hi)
  intro v' t' hl
  rw [Terms.map_insert_contents value_eq_specBT hi] at hl
  by_cases heq : v' = v
  · subst v'
    rw [Kernel.Model.FiniteMap.lookup_put_same] at hl
    cases Option.some.inj hl
    exact ⟨a, τ, hv, ht, hsc, hu, hev⟩
  · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ heq] at hl
    exact h.cache.types v' t' hl

/-- Replacing the checked-type memo with justified entries preserves all cache evidence. -/
theorem CacheOK.setCheckedBT {W G} {R : Rd}
    (checked : table.Table nbe.V)
    (h : CacheOK W G R)
    (hchecked : ∀ k t, TableHas checked k t →
      ∃ (v sc : Std.U32) (a τ : CVal), k.val = v.val * 2 ^ 32 + sc.val ∧ ReadsVal R v a ∧ ReadsVal R t τ ∧
        ScopedBy a.Below τ ∧ UsableBy (G.handles.val v) (G.handles.val t) ∧
        ScopedValueTypingEvidence W G.locals G.scopes (G.handles.val v) sc.val a τ) :
    CacheOK W G ⟨R.names, { R.s with checked }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with checked }, R.environment⟩
  have hx : StoreExtends R R' := checked_store_extendsBT R checked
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
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev⟩ := hchecked k t hk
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a checked-type memo with justified entries preserves the engine invariant. -/
theorem Inv.setCheckedBT {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (checked : table.Table nbe.V) (ready : TableClearable checked)
    (memos : MemoPrefixes W (Rd.ofEngine names {en with s := {en.s with checked}}))
    (hchecked : ∀ k t, TableHas checked k t →
      ∃ (v sc : Std.U32) (a τ : CVal), k.val = v.val * 2 ^ 32 + sc.val ∧
        ReadsVal (Rd.ofEngine names en) v a ∧ ReadsVal (Rd.ofEngine names en) t τ ∧
        ScopedBy a.Below τ ∧ UsableBy (G.handles.val v) (G.handles.val t) ∧
        ScopedValueTypingEvidence W G.locals G.scopes (G.handles.val v) sc.val a τ) :
    Inv W G Δ names { en with s := { en.s with checked } } := by
  have hx := checked_store_extendsBT (Rd.ofEngine names en) checked
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setCheckedBT checked hchecked,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with checked := ready }, memos, h.localFresh⟩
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


/-- A successful table lookup returns an occupied pair. -/
theorem table_get_loopBT {T : Type} {t : table.Table T} {key mask} :
    ∀ i v, table.Table.get_loop t key mask i = ok (some v) → (key, v) ∈ t.slots.val := by
  partial_induct table.Table.get_loop
  intro loop ih i v h
  obtain ⟨⟨k, w⟩, hi, h⟩ := bind_eq_ok h
  have hi' := vec_index hi
  obtain ⟨next, hn, h⟩ := bind_eq_ok h
  change (if k = key then _ else _) = _ at hn
  split at hn
  · rename_i hk
    cases Result.ok_injective hn
    cases Result.ok_injective h
    rw [← hk]
    exact List.mem_of_getElem? hi'
  · split at hn
    · cases Result.ok_injective hn
      simp at h
    · obtain ⟨j, _, hn⟩ := bind_eq_ok hn
      obtain ⟨j', _, hn⟩ := bind_eq_ok hn
      cases Result.ok_injective hn
      exact ih j' v h

/-- A successful table lookup at a nonempty key is cache membership. -/
theorem table_getBT {T : Type} {C D} {t : table.Table T} {key v}
    (h : table.Table.get C D t key = ok (some v)) (hne : key ≠ table.EMPTY) : TableHas t key v := by
  unfold table.Table.get at h
  split at h
  · simp at h
  · obtain ⟨mask, _, h⟩ := bind_eq_ok h
    obtain ⟨home, _, h⟩ := bind_eq_ok h
    exact ⟨table_get_loopBT home v h, hne⟩

/-- The replacement loop locates an existing entry at the requested key. -/
theorem table_insert_loopBT {T : Type} {t : table.Table T} {key mask} :
    ∀ i j, table.Table.insert_loop t key mask i = ok j →
      ∃ x, t.slots.val[j.val]? = some (key, x) := by
  partial_induct table.Table.insert_loop
  intro loop ih i j h
  obtain ⟨⟨k, w⟩, hi, h⟩ := bind_eq_ok h
  have hi' := vec_index hi
  change (if (k != key) = true then _ else _) = _ at h
  split at h
  · obtain ⟨i', _, h⟩ := bind_eq_ok h
    obtain ⟨i'', _, h⟩ := bind_eq_ok h
    exact ih i'' j h
  · rename_i he
    have hk : k = key := by simpa only [bne_iff_ne, not_not] using he
    cases Result.ok_injective h
    exact ⟨w, hk ▸ hi'⟩

/-- An inserted table contains only old pairs and the requested new pair. -/
theorem table_insertBT {T : Type} {C D} {t t' : table.Table T} {key x}
    (h : table.Table.insert C D t key x = ok t') {k y} (hk : TableHas t' k y) :
    (k = key ∧ y = x) ∨ TableHas t k y := by
  unfold table.Table.insert at h
  obtain ⟨⟨p, tab⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hsub, _⟩ := probe_has hp
  cases p with
  | Vacant slot =>
    rcases insert_at_has (C := C) (D := D) h hk with hn | ho
    · exact Or.inl hn
    · exact Or.inr (hsub _ _ ho)
  | Found v =>
    obtain ⟨mask, _, h⟩ := bind_eq_ok h
    obtain ⟨home, _, h⟩ := bind_eq_ok h
    obtain ⟨j, hj, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨oldkey, old⟩, back⟩, hm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨z, hz⟩ := table_insert_loopBT home j hj
    have hm' : tab.slots.val[j.val]? = some (oldkey, old) := by
      simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at hm
      obtain ⟨pair, hr, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      exact vec_index hr
    have he := Option.some.inj (hm'.symm.trans hz)
    have hekey := congrArg Prod.fst he
    rcases vec_index_mut_mem hm (oldkey, x) (k, y) hk.1 with he | ho
    · exact Or.inl ⟨(congrArg Prod.fst he).trans hekey, congrArg Prod.snd he⟩
    · exact Or.inr (hsub _ _ ⟨ho, hk.2⟩)

/-- Issued scopes make packed value keys distinct from the empty sentinel. -/
theorem Inv.pack_nonemptyBT {W G Δ names self v k} (hi : Inv W G Δ names self)
    (h : table.pack v self.scope = ok k) : k ≠ table.EMPTY := by
  have hk := pack_val h
  have hscope := hi.scope.2.2
  have hf := hi.frame.scope
  have hv := v.hBounds
  intro he
  have he' := congrArg UScalar.val he
  rw [table.EMPTY, core.num.U64.MAX] at he'
  change k.val = 18446744073709551615 at he'
  rw [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX] at hscope
  change Δ.scope < 4294967295 at hscope
  simp only [UScalarTy.numBits] at hv
  omega

/-- Inserting a scoped full type preserves the engine invariant. -/
theorem Inv.insertCheckedBT {W G Δ names} {en : nbe.Engine} {v t k checked a τ}
    (hi : Inv W G Δ names en) (hv : ReadsVal (Rd.ofEngine names en) v a)
    (ht : ReadsVal (Rd.ofEngine names en) t τ) (hsc : ScopedBy a.Below τ)
    (hu : UsableBy (G.handles.val v) (G.handles.val t))
    (hev : AtOrigin G (G.handles.val v) Δ fun Δ'' => VTypeD W Δ'' .full a τ)
    (bound : ∀ n, a.LocalPrefix W n → τ.LocalPrefix W n)
    (hp : table.pack v en.scope = ok k)
    (hc : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.checked k t = ok checked) :
    Inv W G Δ names { en with s := { en.s with checked } } := by
  apply hi.setCheckedBT checked (hi.clearable.checked.insert hc)
    (hi.memoPrefixes.insertChecked (pack_val hp) ⟨a, τ, hv, ht, bound⟩ hc)
  intro k' t' hk
  rcases table_insertBT hc hk with ⟨rfl, rfl⟩ | hold
  · refine ⟨v, en.scope, a, τ, pack_val hp, hv, ht, hsc, hu, Δ.params, ?_, ?_⟩
    · simpa only [← hi.frame.scope] using hi.scope.1
    · intro Δ'' hcur hparams hscope huse
      exact (hev Δ'' hcur huse hparams (hscope.trans hi.frame.scope.symm)).variant (hv.tagsFit hi.store.classes)
  · exact hi.cache.checked _ _ hold

/-- Updating only the constant-type memo preserves every store reading. -/
theorem constTypes_store_extendsBT (R : Rd)
    (const_types : std.collections.hash.map.HashMap (Std.U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with const_types }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the constant-type memo with justified entries preserves all cache evidence. -/
theorem CacheOK.setConstTypesBT {W G} {R : Rd}
    (const_types : std.collections.hash.map.HashMap (Std.U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hconstTypes : ∀ n l t, Kernel.Model.FiniteMap.lookup const_types.contents (n, l) = some t →
      ∃ us τ, R.LvlsReads l us ∧ ReadsVal R t τ ∧ Closed τ ∧ G.handles.val t = .independent ∧
        Evidence W G.locals .independent (.constType n us τ)) :
    CacheOK W G ⟨R.names, { R.s with const_types }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with const_types }, R.environment⟩
  have hx : StoreExtends R R' := constTypes_store_extendsBT R const_types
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
    obtain ⟨us, τ, hus, hτ, hs, hi, hev⟩ := hconstTypes n l t ht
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a constant-type memo with justified entries preserves the engine invariant. -/
theorem Inv.setConstTypesBT {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (const_types : std.collections.hash.map.HashMap (Std.U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hconstTypes : ∀ n l t, Kernel.Model.FiniteMap.lookup const_types.contents (n, l) = some t →
      ∃ us τ, (Rd.ofEngine names en).LvlsReads l us ∧ ReadsVal (Rd.ofEngine names en) t τ ∧
        Closed τ ∧ G.handles.val t = .independent ∧
        Evidence W G.locals .independent (.constType n us τ)) :
    Inv W G Δ names { en with s := { en.s with const_types } } := by
  have hx := constTypes_store_extendsBT (Rd.ofEngine names en) const_types
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setConstTypesBT const_types hconstTypes,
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


/-- A handle usable in every local context has independent origin. -/
theorem LocalOrigin.refines_independentBT {o : LocalOrigin} (Δ : Ctx)
    (h : o.Refines .independent) : o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have he := h { Δ with context := c + 1 } trivial
    change c + 1 = c at he
    omega

/-- Reading a list of universe handles preserves its represented arity. -/
theorem view_levels_lengthBT {names self view l levels us}
    (hv : nbe.Engine.view self = ok view) (hl : nbe.View.levels view l = ok levels)
    (hr : (Rd.ofEngine names self).LvlsReads l us) : levels.val.length = us.length := by
  obtain ⟨ls, hls, hreads⟩ := hr
  cases Result.ok_injective hv
  unfold nbe.View.levels at hl
  obtain ⟨i, hi, hl⟩ := bind_eq_ok hl
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hv := vec_index hl
  rw [U32.cast_Usize_val_eq] at hv
  change self.s.lists.val[l.val]? = some ls at hls
  rw [hls] at hv
  cases Option.some.inj hv
  exact hreads.length_eq

/-- Constant memo keys compare their name and universe-list handles. -/
theorem const_key_eqBT : Kernel.Model.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq) := by
  intro a b
  by_cases he : a.1.val = b.1.val <;>
    simp [he, Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, Pair.Insts.CoreCmpPartialEqPair.eq,
    core.cmp.EqU32, core.cmp.PartialEqU32, nbe.List.Insts.CoreCmpEq,
    nbe.List.Insts.CoreCmpPartialEqList, nbe.List.Insts.CoreCmpPartialEqList.eq,
    Prod.ext_iff, UScalar.eq_equiv, Bool.and_eq_true]

/-- Constant memo lookup agrees with finite-map lookup. -/
theorem get_constBT {V : Type} {m : std.collections.hash.map.HashMap (Std.U32 × nbe.List) V
    rustc_hash.FxBuildHasher alloc.alloc.Global} {key out}
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (Std.U32 × nbe.List))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq) m key = ok out) :
    Kernel.Model.FiniteMap.lookup m.contents key = out := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [show core.borrow.Borrow.Blanket (Std.U32 × nbe.List) = ⟨fun k => ok k⟩ from rfl,
    Kernel.Model.search_identity _ const_key_eqBT] at h
  simpa only [bind_ok, Result.ok.injEq, Kernel.Model.FiniteMap.lookup] using h

/-- Updating only the string-type memo preserves every store reading. -/
theorem stringTypes_store_extendsBT (R : Rd)
    (string_types : std.collections.hash.map.HashMap (Std.U32 × Std.U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with string_types }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the string-type memo with justified entries preserves all cache evidence. -/
theorem CacheOK.setStringTypesBT {W G} {R : Rd}
    (string_types : std.collections.hash.map.HashMap (Std.U32 × Std.U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (h : CacheOK W G R)
    (hstringTypes : ∀ e sc t, Kernel.Model.FiniteMap.lookup string_types.contents (e, sc) = some t →
      ∃ n, W.Known W.known.string n ∧ ∀ τ, W.Named n [] τ →
        ScopedEvidence W G .independent sc.val (.stringType .full (.str e) τ)) :
    CacheOK W G ⟨R.names, { R.s with string_types }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with string_types }, R.environment⟩
  have hx : StoreExtends R R' := stringTypes_store_extendsBT R string_types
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
  stringTypes := hstringTypes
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
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing a string-type memo with justified entries preserves the engine invariant. -/
theorem Inv.setStringTypesBT {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (string_types : std.collections.hash.map.HashMap (Std.U32 × Std.U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hstringTypes : ∀ e sc t, Kernel.Model.FiniteMap.lookup string_types.contents (e, sc) = some t →
      ∃ n, W.Known W.known.string n ∧ ∀ τ, W.Named n [] τ →
        ScopedEvidence W G .independent sc.val (.stringType .full (.str e) τ)) :
    Inv W G Δ names { en with s := { en.s with string_types } } := by
  have hx := stringTypes_store_extendsBT (Rd.ofEngine names en) string_types
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setStringTypesBT string_types hstringTypes,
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


/-- Literal-scope memo keys compare both integer handles. -/
theorem string_key_eqBT : Kernel.Model.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro a b
  by_cases he : a.1.val = b.1.val <;>
    simp [he, Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, Pair.Insts.CoreCmpPartialEqPair.eq,
      core.cmp.EqU32, core.cmp.PartialEqU32, Prod.ext_iff, UScalar.eq_equiv]

/-- A positive string-type memo membership test has a stored value. -/
theorem contains_stringBT {m : std.collections.hash.map.HashMap (Std.U32 × Std.U32) nbe.V
    rustc_hash.FxBuildHasher alloc.alloc.Global} {key}
    (h : std.collections.hash.map.HashMap.contains_key (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (Std.U32 × Std.U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) m key = ok true) :
    ∃ t, Kernel.Model.FiniteMap.lookup m.contents key = some t := by
  unfold std.collections.hash.map.HashMap.contains_key at h
  obtain ⟨found, hg, h⟩ := bind_eq_ok h
  rw [show core.borrow.Borrow.Blanket (Std.U32 × Std.U32) = ⟨fun k => ok k⟩ from rfl,
    Kernel.Model.search_identity _ string_key_eqBT] at hg
  have he : Kernel.Model.FiniteMap.lookup m.contents key = found.map Prod.snd := by
    cases Result.ok_injective hg
    rfl
  cases found with
  | none => simp at h
  | some v => exact ⟨v.2, he⟩

end Kernel.Proof.Nbe
