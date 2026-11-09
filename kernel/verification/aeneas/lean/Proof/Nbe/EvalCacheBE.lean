import Proof.Nbe.Bodies
import Proof.Nbe.TableBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Writing the evaluation table leaves every representation reading unchanged. -/
theorem StoreExtends.evalTable (R : Rd) (t : table.Table nbe.V) :
    StoreExtends R ⟨R.names, { R.s with eval := t }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Evaluation table insertion carries the supplied evidence and all old cache evidence. -/
theorem CacheOK.setEval {W G R env e key v t σ a}
    (h : CacheOK W G R)
    (hi : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      R.s.eval key v = ok t)
    (hk : key.val = env.val * 2 ^ 32 + e.val) (hσ : EnvRep R env σ)
    (ha : ReadsVal R v a) (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (G.handles.env env) (G.handles.val v))
    (hev : EvalEvidence W G.locals (G.handles.env env) σ e a) :
    CacheOK W G ⟨R.names, { R.s with eval := t }, R.environment⟩ := by
  have hx := StoreExtends.evalTable R t
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hu, hd⟩
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hu, hev⟩
  eval := fun k v ht => by
    rcases table_insert_has hi ht with ⟨rfl, rfl⟩ | hold
    · exact ⟨env, e, σ, a, hk, hσ.mono hx, ha.mono hx, hsc, hu, hev⟩
    · obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := h.eval k v hold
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

/-- Updating the evaluation memo with prefix-preserving evidence preserves its prefix invariant. -/
theorem StorePrefixInv.setEval {W R env e key v t σ a}
    (h : StorePrefixInv W R)
    (hi : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      R.s.eval key v = ok t)
    (hk : key.val = env.val * 2 ^ 32 + e.val) (hσ : EnvRep R env σ)
    (ha : ReadsVal R v a)
    (hp : ∀ n, TermScoped W n e → σ.LocalPrefix W n → a.LocalPrefix W n) :
    StorePrefixInv W ⟨R.names, { R.s with eval := t }, R.environment⟩ where
  locals := fun id info hi => by
    obtain ⟨a, ha, hc, hp, hv⟩ := h.locals id info hi
    exact ⟨a, ha.mono (StoreExtends.evalTable R t), hc, hp, hv⟩
  eval := fun k w hw => by
    have hx := StoreExtends.evalTable R t
    rcases table_insert_has hi hw with ⟨rfl, rfl⟩ | hold
    · exact ⟨env, e, σ, a, hk, hσ.mono hx, ha.mono hx, hp⟩
    · obtain ⟨env, e, σ, a, hk, hσ, ha, hp⟩ := h.eval k w hold
      exact ⟨env, e, σ, a, hk, hσ.mono hx, ha.mono hx, hp⟩

/-- Inserting evaluation evidence preserves every cache and representation invariant. -/
theorem Inv.setEval {W G Δ names self env e key v t σ a}
    (h : Inv W G Δ names self)
    (hi : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      self.s.eval key v = ok t)
    (hk : key.val = env.val * 2 ^ 32 + e.val)
    (hσ : EnvRep (Rd.ofEngine names self) env σ)
    (ha : ReadsVal (Rd.ofEngine names self) v a) (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (G.handles.env env) (G.handles.val v))
    (hev : EvalEvidence W G.locals (G.handles.env env) σ e a)
    (hp : ∀ n, TermScoped W n e → σ.LocalPrefix W n → a.LocalPrefix W n) :
    Inv W G Δ names { self with s := { self.s with eval := t } } where
  frame := by
    have hx := StoreExtends.evalTable (Rd.ofEngine names self) t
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
    h.store.rootEnv.mono (StoreExtends.evalTable (Rd.ofEngine names self) t), (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩
  handles := ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩
  termScopes := ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩
  cache := h.cache.setEval hi hk hσ ha hsc hu hev
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl rfl rfl rfl
  clearable := { h.clearable with eval := h.clearable.eval.insert hi }
  memoPrefixes := h.memoPrefixes.of_eq (StoreExtends.evalTable (Rd.ofEngine names self) t) rfl rfl rfl rfl
  localFresh := h.localFresh
  prefixes := h.prefixes.setEval hi hk hσ ha hp

end Kernel.Proof.Nbe
