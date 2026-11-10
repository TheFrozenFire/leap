import Proof.Nbe.LeafCacheBE
import Proof.Nbe.AllocationBE
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating the rigid-variable table preserves representation readings. -/
theorem StoreExtends.varsTable (R : Rd) (t : table.Table nbe.V) :
    StoreExtends R ⟨R.names, {R.s with vars := t}, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Rigid-variable table entries retain their typed readings and origin evidence. -/
theorem CacheOK.setVars {W G R} (h : CacheOK W G R) (t : table.Table nbe.V)
    (entries : ∀ k v, TableHas t k v → ∃ (level ty : U32) (τ : CVal),
      k.val = level.val * 2 ^ 32 + ty.val ∧ ReadsVal R ty τ ∧
      ReadsVal R v (.rigidVar level.val τ) ∧ UsableBy (G.handles.val ty) (G.handles.val v)) :
    CacheOK W G ⟨R.names, {R.s with vars := t}, R.environment⟩ := by
  have hx := StoreExtends.varsTable R t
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
  red := fun v slot r hs hm hn => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hs hm hn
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
    obtain ⟨level, ty, τ, hkey, hty, hv, hu⟩ := entries k v hk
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
  extended := h.extended
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
    refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
    rw [hx.vals _ _ hx']; rfl
  pruned := fun e node hn hp => by
    obtain ⟨σ, τ, he, ht, hs, hc, hu⟩ := h.pruned e node hn hp
    exact ⟨σ, τ, he.mono hx, ht.mono hx, hs, hc, hu⟩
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

/-- Replacing the rigid-variable table with justified entries preserves the engine invariant. -/
theorem Inv.setVars {W G Δ names self} (h : Inv W G Δ names self) (t : table.Table nbe.V) (ready : TableClearable t)
    (entries : ∀ k v, TableHas t k v → ∃ (level ty : U32) (τ : CVal),
      k.val = level.val * 2 ^ 32 + ty.val ∧ ReadsVal (Rd.ofEngine names self) ty τ ∧
      ReadsVal (Rd.ofEngine names self) v (.rigidVar level.val τ) ∧
      UsableBy (G.handles.val ty) (G.handles.val v)) :
    Inv W G Δ names {self with s := {self.s with vars := t}} where
  frame := by
    have hx := StoreExtends.varsTable (Rd.ofEngine names self) t
    refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  current := h.current
  scope := h.scope
  world := by
    refine { h.world with terms := ?_ }
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  store := ⟨h.store.extended, h.store.classes, h.store.emptySpine,
    h.store.rootEnv.mono (StoreExtends.varsTable (Rd.ofEngine names self) t), (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩
  handles := ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩
  termScopes := ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩
  cache := h.cache.setVars t entries
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl rfl rfl rfl
  clearable := { h.clearable with vars := ready }
  memoPrefixes := h.memoPrefixes.of_eq (StoreExtends.varsTable (Rd.ofEngine names self) t) rfl rfl rfl rfl
  localFresh := h.localFresh
  prefixes := h.prefixes.transfer (StoreExtends.varsTable (Rd.ofEngine names self) t) rfl rfl


/-- The generated rigid-variable allocator preserves the invariant on cache hits and new slots. -/
theorem fresh_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.FreshSpec W names := by
  intro self i dom v self' call G Δ D inv read active
  unfold nbe.Engine.fresh at call
  obtain ⟨key, packed, call⟩ := bind_eq_ok call
  obtain ⟨⟨probe, table⟩, probed, call⟩ := bind_eq_ok call
  obtain ⟨subset, found⟩ := probe_has probed
  have hi := inv.setVars table (inv.clearable.vars.probe probed) (fun k v h => inv.cache.vars k v (subset k v h))
  have hs := StoreExtends.varsTable (Rd.ofEngine names self) table
  cases probe with
  | Found v =>
    cases Result.ok_injective call
    obtain ⟨level, ty, τ, hkey, typed, reading, usable⟩ := inv.cache.vars key v (subset _ _ (found _ rfl))
    obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed).symm.trans hkey)
    have eq := read.functional typed
    subst τ
    exact ⟨G, Δ, .refl _ _, .refl _, hi, hs.issued, fun _ returned => by
      cases returned; exact ⟨reading.mono hs, usable⟩⟩
  | Vacant slot =>
    obtain ⟨⟨v, en1⟩, pushed, call⟩ := bind_eq_ok call
    obtain ⟨table', inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨atEnd, vals, values, rfl⟩ := push_structure pushed
    have occupied := read.isSome
    have different : dom ≠ v := by
      intro eq
      obtain ⟨val, raw⟩ := Option.isSome_iff_exists.mp occupied
      obtain ⟨slot, stored, _⟩ := Option.map_eq_some_iff.mp raw
      have bound := (List.getElem?_eq_some_iff.mp stored).1
      change dom.val < self.s.vals.val.length at bound
      rw [eq] at bound
      change v.val = self.s.vals.val.length at atEnd
      omega
    have parts : SlotOrigins W (G.withVal v (G.handles.val dom)).handles
        (Rd.ofEngine names {self with s := {self.s with vars := table, vals := vals}})
        v (.Neutral (.Var i dom) 0#u32) := by
      refine ⟨inv.store.emptySpine, ?_, ?_, ?_⟩
      · simp only [Ghost.withVal, Function.update_self]
        rw [inv.handles.empty]
        exact LocalOrigin.Refines.independent _
      · obtain ⟨val, raw⟩ := Option.isSome_iff_exists.mp occupied
        obtain ⟨slot, stored, value⟩ := Option.map_eq_some_iff.mp raw
        refine Option.isSome_iff_exists.mpr ⟨val, Option.map_eq_some_iff.mpr ⟨slot, ?_, value⟩⟩
        change vals.val[dom.val]? = some slot
        rw [values, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1]
        exact stored
      · simp only [Ghost.withVal, Function.update_self, Function.update_of_ne different]
        exact fun _ h => h
    obtain ⟨hi1, hg1, hs1, raw⟩ := hi.push pushed (G.handles.val dom) parts
      (by intro n l c sp h; cases h) trivial (by intro e h; cases h)
      (by intro lid sp h; cases h) trivial
    have growth := hs.trans hs1
    have read1 : ReadsVal _ v (.rigidVar i.val D) := .neutral raw (.rigid (read.mono growth)) .nil
    have usable : UsableBy (G.handles.val dom) ((G.withVal v (G.handles.val dom)).handles.val v) := by
      simp only [Ghost.withVal, Function.update_self]
      exact fun _ h => h
    have typed1 := read.mono growth
    have hi2 := hi1.setVars table' (TableClearable.insert_at inserted) (by
      intro k w entry
      rcases insert_at_has inserted entry with ⟨rfl, rfl⟩ | previous
      · refine ⟨i, dom, D, pack_val packed, typed1, read1, ?_⟩
        simpa only [Ghost.withVal, Function.update_of_ne different] using usable
      · exact hi1.cache.vars k w previous)
    have hs2 := StoreExtends.varsTable (Rd.ofEngine names {self with s := {self.s with vars := table, vals := vals}}) table'
    refine ⟨G.withVal v (G.handles.val dom), Δ, (GhostExtends.refl G _).trans hg1 hs, .refl _, hi2,
      ((hs.issued : EngineExtends G G _ _).trans
        (hs1.issued (EvaluatorIssuance.push (G := G) (o := G.handles.val dom) pushed (fun c equal => by
          exact (LocalOrigin.activeContext active equal).trans inv.frame.context)))).trans hs2.issued, ?_⟩
    intro w returned
    cases returned
    exact ⟨read1.mono hs2, usable⟩

end Kernel.Proof.Nbe
