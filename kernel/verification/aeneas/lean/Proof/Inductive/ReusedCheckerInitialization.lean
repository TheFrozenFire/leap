import Proof.Inductive.CheckerDefaultInitialization
import Proof.Nbe.PrefixOrigin

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Every context mentioned by the reused store or its ghost has already been issued. These bounds exclude future lazy-local entries and future context-dependent values. -/
structure StoreContextBounds (G : Ghost) (store : nbe.Store) : Prop where
  locals : ∀ context index declaration, G.locals context index = some declaration → context ≤ store.context.val
  values : ∀ (handle : nbe.V) value context, (store.vals.val[handle.val]?).map nbe.Slot.val = some value →
    G.handles.val handle = .dependent context → context ≤ store.context.val
  localIds : ∀ context index ty value handle,
    Kernel.Model.FiniteMap.lookup store.local_ids.contents (context, index, ty, value) = some handle →
    context.val ≤ store.context.val

/-- Successful checker creation issues exactly the next local-context tag, without wrapping. -/
theorem checker_new_context {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    checker.en.s.context.val = store.context.val + 1 := by
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  unfold nbe.Store.new_local_context at context
  obtain ⟨tag, added, context⟩ := bind_eq_ok context
  cases Result.ok_injective context
  simp only [lift, bind_ok] at created
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  obtain ⟨scopes, shape⟩ := engine_new_store_shape call
  have step := UScalar.add_equiv store.context 1#u32
  rw [added] at step
  simpa only [shape, Result.match.ok, UScalar.ofNatCore_val_eq] using step.2.1

/-- A default store has no issued local entries or dependent values in the initial ghost. -/
theorem store_default_contextBounds {store engine parameters} (W : World)
    (created : nbe.Store.Insts.CoreDefaultDefault.default = ok store) :
    StoreContextBounds (checkerInitialGhost engine parameters) store := by
  constructor
  · intro context index declaration absent
    cases absent
  · intro handle value context stored independent
    cases independent
  · intro context index ty value handle present
    rw [(defaultStore_spec store created engine.env.name_keys engine.env W).1.localIds _] at present
    cases present

/-- Reissuing a checker context preserves the store's context bounds, including occupied entries from every earlier context. -/
theorem StoreContextBounds.checker_new {G terms environment store params checker}
    (bounds : StoreContextBounds G store)
    (created : check.Checker.new terms environment store params = ok checker) :
    StoreContextBounds G checker.en.s := by
  obtain ⟨scopes, context, shape⟩ := checker_new_store_shape created
  have next := checker_new_context created
  constructor
  · intro context index declaration present
    have := bounds.locals context index declaration present
    omega
  · intro handle value context present origin
    have := bounds.values handle value context (by simpa only [shape] using present) origin
    omega
  · intro context index ty value handle present
    have := bounds.localIds context index ty value handle (by simpa only [shape] using present)
    omega

/-- Reusing a store retains the occupied selected-frame storage needed by key-environment normalization. -/
theorem checker_new_reused_frameStorage {terms environment store params checker names}
    (complete : FrameStorage ⟨names, store, environment⟩)
    (created : check.Checker.new terms environment store params = ok checker) :
    FrameStorage (Rd.ofEngine names checker.en) := by
  obtain ⟨scopes, context, shape⟩ := checker_new_store_shape created
  have environmentEq := (checker_new_shape created).2.1
  change FrameStorage ⟨names, checker.en.s, checker.en.env⟩
  rw [shape, environmentEq]
  exact complete

/-- Scope-table and context changes preserve all immutable representation readings. -/
theorem store_extends_scope_context (R : Rd) (scopes context) :
    StoreExtends R ⟨R.names, {R.s with scopes := scopes, context := context}, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Scope-table and context changes preserve occupied cache evidence once every selected scope has its ghost reading. -/
theorem cache_scope_context {W G R scopes context}
    (cache : CacheOK W G R)
    (issued : ∀ ps u p scope, Kernel.Model.FiniteMap.lookup scopes.contents (ps, u, p) = some scope →
      ∃ parameters, List.Forall₂ (fun parameter nm => ∃ leanName, NameReads R.names parameter leanName ∧
        nm = ConLeche.Name.ofLeanName leanName) ps.val parameters ∧ G.scopes scope.val = some parameters) :
    CacheOK W G ⟨R.names, {R.s with scopes := scopes, context := context}, R.environment⟩ := by
  have hx := store_extends_scope_context R scopes context
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := cache.types v t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hu, hd⟩
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := cache.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hu, hev⟩
  eval := fun k v ht => by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := cache.eval k v ht
    exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hu, hev⟩
  domains := fun v slot hs hd => by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := cache.domains v slot hs hd
    exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
  whnf := fun v slot r hs hm => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := cache.whnf v slot r hs hm
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  red := fun v slot r hs hm hn => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := cache.red v slot r hs hm hn
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  equal := fun i hi k hk => by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := cache.equal i hi k hk
    exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩
  checked := fun k t hk => by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev⟩ := cache.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha.mono hx, hτ.mono hx, hs, hu, hev⟩
  props := fun v b hp => by
    obtain ⟨a, ha, hev⟩ := cache.props v b hp
    exact ⟨a, ha.mono hx, hev⟩
  constTypes := fun n l t ht => by
    obtain ⟨us, τ, hus, hτ, hs, hi, hev⟩ := cache.constTypes n l t ht
    exact ⟨us, τ, hx.lvls hus, hτ.mono hx, hs, hi, hev⟩
  unfolded := fun n l t ht => by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hi, hev⟩ := cache.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hx.lvls hus, ha.mono hx, hb, hd, hk, hs, hl, hi, hev⟩
  rules := fun recursor rhs l t ht => by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hi, hev⟩ :=
      cache.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl, ha.mono hx,
      hb, hi, hev⟩
  native := cache.native
  signatures := cache.signatures
  consts := fun k v hk => by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := cache.consts k v hk
    exact ⟨subst, e, f, a, hkey, hx.subst hf, ha.mono hx, hb, hi, hev⟩
  literals := fun e v hl => by
    obtain ⟨a, ha, hb, hi, hev⟩ := cache.literals e v hl
    exact ⟨a, ha.mono hx, hb, hi, hev⟩
  constInfer := fun k t l checked hk => by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hl, hτ, hb, hi, hct, hev⟩ :=
      cache.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hx.subst hf, hn, hargs, hx.lvls hl, hτ.mono hx, hb,
      hi, hct, hev⟩
  stringTypes := cache.stringTypes
  levelEqs := cache.levelEqs.mono hx.levels
  scopes := issued
  sorts := fun l v hl => by
    obtain ⟨u, hu, hv, hi⟩ := cache.sorts l v hl
    exact ⟨u, hx.lvl hu, hv.mono hx, hi⟩
  natIds := fun b v hb => by
    obtain ⟨k, hk, hv, hi⟩ := cache.natIds b v hb
    exact ⟨k, hk, hv.mono hx, hi⟩
  vars := fun k v hk => by
    obtain ⟨level, ty, τ, hkey, hty, hv, hu⟩ := cache.vars k v hk
    exact ⟨level, ty, τ, hkey, hty.mono hx, hv.mono hx, hu⟩
  heads := fun k v hk => by
    obtain ⟨n, l, us, c, hkey, hus, hv, hi⟩ := cache.heads k v hk
    exact ⟨n, l, us, c, hkey, hx.lvls hus, hv.mono hx, hi⟩
  apps := fun k v hk => by
    obtain ⟨f, a, hd, es, ca, hkey, hf, ha, hv, hu⟩ := cache.apps k v hk
    exact ⟨f, a, hd, es, ca, hkey, hf.mono hx, ha.mono hx, hv.mono hx, hu⟩
  projApps := fun f elim v hl => by
    obtain ⟨hd, es, ce, hf, he, hv, hu⟩ := cache.projApps f elim v hl
    exact ⟨hd, es, ce, hf.mono hx, he.mono hx, hv.mono hx, hu⟩
  extended := cache.extended
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := cache.frameIds hh f hk
    refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
    rw [hx.vals _ _ hx']; rfl
  pruned := fun e node hn hp => by
    obtain ⟨σ, τ, he, ht, hs, hc, hu⟩ := cache.pruned e node hn hp
    exact ⟨σ, τ, he.mono hx, ht.mono hx, hs, hc, hu⟩
  substIds := fun n l s hs => by
    obtain ⟨sb, d, us, hsb, hd, hus, hr, hi⟩ := cache.substIds n l s hs
    exact ⟨sb, d, us, hx.substs _ _ hsb, hd, hx.lvls hus, hr.mono hx, hi⟩
  substLevels := fun s l r hl => by
    obtain ⟨f, u, hf, hu, hr⟩ := cache.substLevels s l r hl
    exact ⟨f, u, hx.subst hf, hx.lvl hu, hx.lvl hr⟩
  substLists := fun s l r hl => by
    obtain ⟨f, us, hf, hus, hr⟩ := cache.substLists s l r hl
    exact ⟨f, us, hx.subst hf, hx.lvls hus, hx.lvls hr⟩
  imported := fun l r hl => by
    obtain ⟨u, hu, hr⟩ := cache.imported l r hl
    exact ⟨u, hu, hx.lvl hr⟩
  constLists := fun e l hl => by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := cache.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (cache.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := cache.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- A reused store starts a fresh lazy frame. The source invariant supplies every occupied-cache and representation clause; context bounds supply freshness, and scope issuance supplies the scope-cache clause. -/
theorem checker_new_reused_inv {W G Δ names before params checker parameters}
    (invariant : Inv W G Δ names before)
    (contexts : StoreContextBounds G before.s)
    (scopes : StoreScopeBoundsBT before.s)
    (created : check.Checker.new before.t before.env before.s params = ok checker)
    (matching : StructuralWorldMatches W names checker.en)
    (universes : List.Forall₂ (CNameReads before.env) params.val parameters)
    (selected : G.scopes checker.en.scope.val = some parameters)
    (issued : ∀ ps u p scope, Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (ps, u, p) = some scope →
      ∃ parameters, List.Forall₂ (fun parameter nm => ∃ leanName, NameReads names parameter leanName ∧
        nm = ConLeche.Name.ofLeanName leanName) ps.val parameters ∧ G.scopes scope.val = some parameters) :
    Inv W G (checkerInitialFrame checker.en parameters) names checker.en := by
  obtain ⟨scopeTable, context, shape⟩ := checker_new_store_shape created
  obtain ⟨termsEq, environmentEq, paramsEq, empty, depth, depth'⟩ := checker_new_shape created
  obtain ⟨nodesEmpty, metadataEmpty⟩ := checker_new_empty_views created
  have next := checker_new_context created
  have frameEmpty : ∀ index, G.locals checker.en.s.context.val index = none := by
    intro index
    cases entry : G.locals checker.en.s.context.val index with
    | none => rfl
    | some declaration => have := contexts.locals _ _ _ entry; omega
  have fresh : ∀ index ty value, Kernel.Model.FiniteMap.lookup checker.en.s.local_ids.contents
      (checker.en.s.context, index, ty, value) = none := by
    intro index ty value
    rw [checker_new_local_ids created]
    cases entry : Kernel.Model.FiniteMap.lookup before.s.local_ids.contents
        (checker.en.s.context, index, ty, value) with
    | none => rfl
    | some handle => have := contexts.localIds _ _ _ _ _ entry; omega
  have independent : ∀ handle value, (Rd.ofEngine names checker.en).slotVal handle = some value →
      G.UsableVal (checkerInitialFrame checker.en parameters) handle → G.handles.val handle = .independent := by
    intro handle value stored usable
    cases origin : G.handles.val handle with
    | independent => rfl
    | dependent context =>
      have same : checker.en.s.context.val = context := by
        simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows, checkerInitialFrame] using usable
      have bounded := contexts.values handle value context
        (by simpa only [Rd.ofEngine, Rd.slotVal, shape] using stored) origin
      omega
  have store : StoreInv W (Rd.ofEngine names checker.en) := by
    change StoreInv W ⟨names, checker.en.s, checker.en.env⟩
    rw [shape, environmentEq]
    exact store_invariant_scope_context invariant.store
  have growth : StoreExtends (Rd.ofEngine names before) (Rd.ofEngine names checker.en) := by
    simpa only [Rd.ofEngine, shape, environmentEq] using
      store_extends_scope_context (Rd.ofEngine names before) scopeTable context
  have handles : HandlesOK W G.handles (Rd.ofEngine names checker.en) := by
    change HandlesOK W G.handles ⟨names, checker.en.s, checker.en.env⟩
    rw [shape, environmentEq]
    exact {invariant.handles with}
  refine ⟨checker_new_frameMatches created universes fresh, ?_, ?_, matching, store, ?_, handles,
    ?_, ?_, ?_, ?_, ?_, ?_, invariant.localFresh⟩
  · funext index
    exact (frameEmpty index).symm
  · exact ⟨selected, checker_new_scope_bounds scopes created⟩
  · change CacheOK W G ⟨names, checker.en.s, checker.en.env⟩
    rw [shape, environmentEq]
    exact cache_scope_context invariant.cache (by simpa only [shape] using issued)
  · refine ⟨?_, ?_, ?_⟩
    · intro index ty value absent
      cases absent
    · intro handle value stored usable
      have origin := independent handle value stored usable
      obtain ⟨slot, raw, equal⟩ := Option.map_eq_some_iff.mp stored
      have parts := equal ▸ handles.slots handle slot raw
      cases value <;> try trivial
      all_goals first
        | exact ⟨.of_no_free (fun free => parts.2.2 (.inl free) origin),
            .of_no_free (fun free => parts.2.2 (.inr free) origin)⟩
        | exact .of_no_free (fun free => parts.2.2.2.2 free origin)
    · intro handle lid spine stored usable
      exact (handles.localHeads handle lid spine stored (independent handle _ stored usable)).elim
  · exact invariant.prefixes.transfer growth (by simp only [Rd.ofEngine, shape]) (by simp only [Rd.ofEngine, shape])
  · obtain ⟨assignment, wellformed, _, _, stored, bound⟩ := invariant.termStore
    refine ⟨assignment, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [termsEq, environmentEq] using wellformed
    · rw [nodesEmpty]; exact List.nil_prefix
    · rw [metadataEmpty]; exact List.nil_prefix
    · simpa only [termsEq] using stored
    · simpa only [termsEq] using bound
  · exact ⟨by simpa only [Rd.ofEngine, Rd.slotVal, shape] using invariant.termRoots.slots,
      by simpa only [Rd.ofEngine, shape] using invariant.termRoots.locals,
      by intro index ty value absent; cases absent⟩
  · rw [shape]; exact {invariant.clearable with}
  · exact invariant.memoPrefixes.of_eq growth (by simp only [Rd.ofEngine, shape]) (by simp only [Rd.ofEngine, shape])
      (by simp only [Rd.ofEngine, shape]) (by simp only [Rd.ofEngine, shape])

end Kernel.Proof.Inductive
