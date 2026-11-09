import Proof.Nbe.Contracts
import Proof.Nbe.Scope

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Scoping of captured cells -/

/-! ## The invariant across environment growth and memo writes -/

/-- Cache evidence survives append-only growth of the store that replaces only
its slots, environments and extension table, given the evidence of the memo
fields, the extension table and the pruning memos of the new store. -/
theorem CacheOK.transfer {W G} {R R' : Rd} {vals : alloc.vec.Vec nbe.Slot}
    {envs : alloc.vec.Vec nbe.EnvNode} {ext : table.Table nbe.EnvId}
    (hR : R' = ⟨R.names, { R.s with vals := vals, envs := envs, extended := ext }, R.environment⟩)
    (h : CacheOK W G R) (hx : StoreExtends R R')
    (hdom : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot →
      slot.dom ≠ nbe.NONE → ∃ a D, ReadsVal R' v a ∧ ReadsVal R' slot.dom D ∧ ScopedBy a.Below D ∧
        UsableBy (G.handles.val v) (G.handles.val slot.dom) ∧
        DomainEvidence W G.locals (G.handles.val v) a D)
    (hwhnf : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R'.s.vals.val[v.val]? = some slot →
      Memo slot.whnf = some r → ∃ a b, ReadsVal R' v a ∧ ReadsVal R' r b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.whnf a b))
    (hred : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R'.s.vals.val[v.val]? = some slot →
      Memo slot.red = some r → r.val ≠ U32.max - 1 → ∃ a b, ReadsVal R' v a ∧ ReadsVal R' r b ∧
        ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b))
    (hext : ∀ (k : Std.U64) (e : nbe.EnvId), TableHas R'.s.extended k e →
      ∃ (parent : nbe.EnvId) (value : nbe.V), k.val = parent.val * 2 ^ 32 + value.val ∧
        (R'.envAt parent).isSome ∧ (R'.slotVal value).isSome ∧ (R'.envAt e).isSome ∧
        UsableBy ((G.handles.env parent).join (G.handles.val value)) (G.handles.env e))
    (hpr : ∀ (e : nbe.EnvId) (node : nbe.EnvNode), R'.s.envs.val[e.val]? = some node →
      node.pruned ≠ nbe.ROOT → ∃ σ σ', EnvRep R' e σ ∧ EnvRep R' node.pruned σ' ∧
        σ'.subst = σ.subst ∧ (∀ i, σ'.cell i = if node.pruned_mask.val.testBit i then σ.cell i else none) ∧
        UsableBy (G.handles.env e) (G.handles.env node.pruned)) :
    CacheOK W G R' := by
  subst hR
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
  domains := hdom
  whnf := hwhnf
  red := hred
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
  extended := hext
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
    refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
    rw [hx.vals _ _ hx']; rfl
  pruned := hpr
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

theorem Reads.isSome {R : Rd} {v : nbe.V} {a : CVal} (h : ReadsVal R v a) : (R.slotVal v).isSome := by
  cases h <;> simp_all

theorem EnvRep.isSome {R : Rd} {e : nbe.EnvId} {σ : CEnv} (h : EnvRep R e σ) : (R.envAt e).isSome := by
  cases h <;> simp_all

/-- A stored environment's identity is below `STUCK`. -/
theorem StoreBounds.env_lt {R : Rd} {e : nbe.EnvId} {σ : CEnv} (hb : StoreBounds R.s)
    (h : EnvRep R e σ) : e.val < U32.max - 1 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.isSome
  obtain ⟨n, hn, -⟩ := Option.map_eq_some_iff.mp hx
  have := (List.getElem?_eq_some_iff.mp hn).1
  have := hb.envs
  omega

/-- Cache evidence is kept by a ghost state agreeing on the origins of the
store's handles. -/
theorem CacheOK.ghost {W G G'} {R : Rd} (h : CacheOK W G R) (hs : G'.scopes = G.scopes)
    (hl : G'.locals = G.locals)
    (hv : ∀ v, (R.slotVal v).isSome → G'.handles.val v = G.handles.val v)
    (he : ∀ e, (R.envAt e).isSome → G'.handles.env e = G.handles.env e) : CacheOK W G' R := by
  have sev : ∀ {o stamp f}, ScopedEvidence W G o stamp f → ScopedEvidence W G' o stamp f := by
    intro o stamp f h
    obtain ⟨ps, hp, hf⟩ := h
    exact ⟨ps, hs ▸ hp, fun Δ hc => hf Δ (hl ▸ hc)⟩
  have iev : ∀ {o stamp σ e τ}, InferEvidence W G o stamp σ e τ → InferEvidence W G' o stamp σ e τ := by
    intro o stamp σ e τ h
    exact ⟨fun z => hl ▸ h.1 z, fun z => hl ▸ h.2.1 z, fun z a => sev (h.2.2 z a)⟩
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hsc, hu, hd⟩ := h.types v t ht
    refine ⟨a, τ, ha, hτ, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hτ.isSome]; exact hu
    · rw [hv _ ha.isSome, hl]; exact hd
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, hen, hτ, hsc, hu, hev⟩ := h.infer k t stamp ht
    refine ⟨env, e, σ, τ, hk, hen, hτ, hsc, ?_, ?_⟩
    · rw [he _ hen.isSome, hv _ hτ.isSome]; exact hu
    · rw [he _ hen.isSome]; exact iev hev
  eval := fun k v ht => by
    obtain ⟨env, e, σ, a, hk, hen, ha, hsc, hu, hev⟩ := h.eval k v ht
    refine ⟨env, e, σ, a, hk, hen, ha, hsc, ?_, ?_⟩
    · rw [he _ hen.isSome, hv _ ha.isSome]; exact hu
    · rw [he _ hen.isSome, hl]; exact hev
  domains := fun v slot hsl hd => by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains v slot hsl hd
    refine ⟨a, D, ha, hD, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hD.isSome]; exact hu
    · rw [hv _ ha.isSome, hl]; exact hev
  whnf := fun v slot r hsl hm => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hsl hm
    refine ⟨a, b, ha, hb, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hb.isSome]; exact hu
    · rw [hv _ ha.isSome, hl]; exact hev
  red := fun v slot r hsl hm hst => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hsl hm hst
    refine ⟨a, b, ha, hb, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hb.isSome]; exact hu
    · rw [hv _ ha.isSome, hl]; exact hev
  equal := fun i hi k hk => by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    refine ⟨x, y, a, b, hkey, ha, hb, ?_⟩
    rw [hv _ ha.isSome, hv _ hb.isSome, hl]; exact hev
  checked := fun k t hk => by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hsc, hu, hev⟩ := h.checked k t hk
    refine ⟨v, sc, a, τ, hkey, ha, hτ, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hτ.isSome]; exact hu
    · rw [hv _ ha.isSome, hl, hs]; exact hev
  props := fun v b hp => by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha, by rw [hv _ ha.isSome, hl]; exact hev⟩
  constTypes := fun n l t ht => by
    obtain ⟨us, τ, hus, hτ, hsc, hi, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hus, hτ, hsc, by rw [hv _ hτ.isSome]; exact hi, hl ▸ hev⟩
  unfolded := fun n l t ht => by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hsf, hlen, hi, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hsf, hlen,
      by rw [hv _ ha.isSome]; exact hi, hl ▸ hev⟩
  rules := fun recursor rhs l t ht => by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hlen, ha, hb, hi, hev⟩ :=
      h.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hlen, ha, hb,
      by rw [hv _ ha.isSome]; exact hi, hl ▸ hev⟩
  native := h.native
  signatures := fun n sig i hsg hi =>
    ⟨fun hb => hl ▸ (h.signatures n sig i hsg hi).1 hb, (h.signatures n sig i hsg hi).2⟩
  consts := fun k v hk => by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := h.consts k v hk
    exact ⟨subst, e, f, a, hkey, hf, ha, hb, by rw [hv _ ha.isSome]; exact hi, hl ▸ hev⟩
  literals := fun e v hlit => by
    obtain ⟨a, ha, hb, hi, hev⟩ := h.literals e v hlit
    exact ⟨a, ha, hb, by rw [hv _ ha.isSome]; exact hi, hl ▸ hev⟩
  constInfer := fun k t l checked hk => by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hls, hτ, hb, hi, hct, hev⟩ :=
      h.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hls, hτ, hb,
      by rw [hv _ hτ.isSome]; exact hi, hl ▸ hct, fun σ hσ => iev (hev σ hσ)⟩
  stringTypes := fun e scope t hst => by
    obtain ⟨n, hn, hev⟩ := h.stringTypes e scope t hst
    exact ⟨n, hn, fun τ hτ => sev (hev τ hτ)⟩
  levelEqs := h.levelEqs
  scopes := fun ps u p s hsc => by
    obtain ⟨cps, hcps, hg⟩ := h.scopes ps u p s hsc
    exact ⟨cps, hcps, hs ▸ hg⟩
  sorts := fun l v hsl => by
    obtain ⟨u, hu, hr, hi⟩ := h.sorts l v hsl
    exact ⟨u, hu, hr, by rw [hv _ hr.isSome]; exact hi⟩
  natIds := fun b v hb => by
    obtain ⟨k, hk, hr, hi⟩ := h.natIds b v hb
    exact ⟨k, hk, hr, by rw [hv _ hr.isSome]; exact hi⟩
  vars := fun k v hk => by
    obtain ⟨level, ty, τ, hkey, hty, hr, hu⟩ := h.vars k v hk
    exact ⟨level, ty, τ, hkey, hty, hr, by rw [hv _ hty.isSome, hv _ hr.isSome]; exact hu⟩
  heads := fun k v hk => by
    obtain ⟨n, l, us, c, hkey, hus, hr, hi⟩ := h.heads k v hk
    exact ⟨n, l, us, c, hkey, hus, hr, by rw [hv _ hr.isSome]; exact hi⟩
  apps := fun k v hk => by
    obtain ⟨f, a, hd, es, ca, hkey, hf, ha, hr, hu⟩ := h.apps k v hk
    exact ⟨f, a, hd, es, ca, hkey, hf, ha, hr,
      by rw [hv _ hf.isSome, hv _ ha.isSome, hv _ hr.isSome]; exact hu⟩
  projApps := fun f elim v hp => by
    obtain ⟨hd, es, ce, hf, hel, hr, hu⟩ := h.projApps f elim v hp
    exact ⟨hd, es, ce, hf, hel, hr, by rw [hv _ hf.isSome, hv _ hr.isSome]; exact hu⟩
  extended := fun k e hk => by
    obtain ⟨parent, value, hkey, hp, hval, hen, hu⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hp, hval, hen, by rw [he _ hp, hv _ hval, he _ hen]; exact hu⟩
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
    refine ⟨node, fr, σ, hn, hf, hfr, hσ, hex, fun Δ hall => ?_⟩
    rw [he _ hσ.isSome]
    exact hu Δ fun i v hi hb hfv => by rw [← hv _ (hex i v hi hb hfv)]; exact hall i v hi hb hfv
  pruned := fun e node hn hp => by
    obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ, hσ', hsub, hcell, by rw [he _ hσ.isSome, he _ hσ'.isSome]; exact hu⟩
  substIds := fun n l s hsi => by
    obtain ⟨sb, d, us, hsb, hd, hus, hr, hi⟩ := h.substIds n l s hsi
    exact ⟨sb, d, us, hsb, hd, hus, hr, by rw [he _ hr.isSome]; exact hi⟩
  substLevels := h.substLevels
  substLists := h.substLists
  imported := h.imported
  constLists := h.constLists
  listIds := h.listIds
  localIds := fun c i ty value v hli => by
    obtain ⟨hsv, ho⟩ := h.localIds c i ty value v hli
    exact ⟨hsv, by rw [hv _ hsv]; exact ho⟩ }

/-- The ghost state with origin `o` for environment `e`. -/
def Ghost.withEnv (G : Ghost) (e : nbe.EnvId) (o : LocalOrigin) : Ghost :=
  { G with handles := { G.handles with env := Function.update G.handles.env e o } }

theorem envAt_none_of_length {R : Rd} {e : nbe.EnvId} (h : R.s.envs.val.length ≤ e.val) :
    R.envAt e = none := by
  simp [Rd.envAt, List.getElem?_eq_none h]

theorem StoreExtends.isSome_env {R R' : Rd} (hx : StoreExtends R R') {e : nbe.EnvId}
    (h : (R.envAt e).isSome) : (R'.envAt e).isSome := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [hx.envs _ _ hx']; rfl

theorem StoreExtends.isSome_val {R R' : Rd} (hx : StoreExtends R R') {v : nbe.V}
    (h : (R.slotVal v).isSome) : (R'.slotVal v).isSome := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [hx.vals _ _ hx']; rfl

theorem StoreExtends.isSome_spine {R R' : Rd} (hx : StoreExtends R R') {sp : Nat}
    (h : (R.s.spines.val[sp]?).isSome) : (R'.s.spines.val[sp]?).isSome := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [hx.spines _ _ hx']; rfl

/-- Handle coherence survives growth of the environment storage that keeps the
other parts of the store, under a ghost agreeing on the existing environments,
given the coherence of the new environment nodes. -/
theorem HandlesOK.envs_grow {W H H'} {R R' : Rd} (h : HandlesOK W H R) (hx : StoreExtends R R')
    (hvals : R'.s.vals = R.s.vals) (hspines : R'.s.spines = R.s.spines)
    (hframes : R'.s.frames = R.s.frames) (hfv : R'.s.frame_values = R.s.frame_values)
    (hlocals : R'.s.locals = R.s.locals) (hsubsts : R'.s.substs = R.s.substs)
    (hv : H'.val = H.val) (hsp : H'.spine = H.spine)
    (he : ∀ e, (R.envAt e).isSome → H'.env e = H.env e)
    (hold : ∀ (e : nbe.EnvId) node, R'.s.envs.val[e.val]? = some node → (R.envAt e).isSome →
      R.s.envs.val[e.val]? = some node)
    (hnew : ∀ (e : nbe.EnvId) node, R'.s.envs.val[e.val]? = some node → R.envAt e = none →
      node.frame = nbe.NONE ∧ node.len ≠ 0#u32 ∧ (R'.envAt node.parent).isSome ∧
      (R'.slotVal node.value).isSome ∧ (H'.env node.parent).Refines (H'.env e) ∧
      (H'.val node.value).Refines (H'.env e))
    (hroot : (R.envAt nbe.ROOT).isSome) : HandlesOK W H' R' where
  slots v slot hs := by
    rw [hvals] at hs
    have := h.slots v slot hs
    unfold SlotOrigins at this ⊢
    split at this
    · obtain ⟨h1, h2, h3⟩ := this
      refine ⟨by rw [hspines]; exact h1, by rw [hsp, hv]; exact h2, ?_⟩
      unfold HeadOrigins at h3 ⊢
      split at h3
      · exact ⟨hx.isSome_val h3.1, by rw [hv]; exact h3.2⟩
      · obtain ⟨info, hi, h1, h2, back, origin⟩ := h3
        exact ⟨info, by rw [hlocals]; exact hi, hx.isSome_val h1, by rw [hv]; exact h2,
          hx.vals _ _ back, by rw [hv]; exact origin⟩
      · trivial
    · obtain ⟨h1, h2, h3⟩ := this
      exact ⟨hx.isSome_env h1, by rw [he _ h1, hv]; exact h2, by rw [hv]; exact h3⟩
    · obtain ⟨h1, h2, h3⟩ := this
      exact ⟨hx.isSome_env h1, by rw [he _ h1, hv]; exact h2, by rw [hv]; exact h3⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨hx.isSome_val h1, by rw [hv]; exact h2, hx.isSome_env h3, by rw [he _ h3, hv]; exact h4,
        by rw [hv]; exact h5⟩
    all_goals trivial
  envs e node hn := by
    by_cases hex : (R.envAt e).isSome
    · have hn0 := hold e node hn hex
      obtain ⟨h1, h2⟩ := h.envs e node hn0
      refine ⟨fun hf hl => ?_, fun hf fr hfr i v hb hfvv => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := h1 hf hl
        exact ⟨hx.isSome_env a1, hx.isSome_val a2, by rw [he _ a1, he _ hex]; exact a3,
          by rw [hv, he _ hex]; exact a4⟩
      · rw [hframes] at hfr
        have hfvv' : frameValue R.s fr i = some v := by
          simpa [frameValue, hfv] using hfvv
        obtain ⟨a1, a2⟩ := h2 hf fr hfr i v hb hfvv'
        exact ⟨hx.isSome_val a1, by rw [hv, he _ hex]; exact a2⟩
    · have hnone : R.envAt e = none := by simpa using hex
      obtain ⟨hf, hl, a1, a2, a3, a4⟩ := hnew e node hn hnone
      exact ⟨fun _ _ => ⟨a1, a2, a3, a4⟩, fun hf' => absurd hf hf'⟩
  spines sp node hne hs := by
    rw [hspines] at hs
    obtain ⟨h1, h2, h3⟩ := h.spines sp node hne hs
    exact ⟨by rw [hspines]; exact h1, by rw [hsp]; exact h2,
      fun a ha => ⟨hx.isSome_val (h3 a ha).1, by rw [hv, hsp]; exact (h3 a ha).2⟩⟩
  root := by rw [he _ hroot]; exact h.root
  empty := by rw [hsp]; exact h.empty
  localHeads := h.localHeads.congr (by intro v; simp [Rd.slotVal, hvals]) hv
  unused := ⟨hx.vals _ _ h.unused.1, by rw [hv]; exact h.unused.2⟩
  substRoots i sb hs := by
    obtain ⟨node, hn, hi, hf, hl, ho⟩ := h.substRoots i sb (by simpa only [hsubsts] using hs)
    exact ⟨node, hx.envs _ _ hn, hi, hf, hl, (he _ (by rw [hn]; rfl)).trans ho⟩

/-- Growing the environment storage by `extend` keeps the invariant: a new
environment takes the join of its parent's and value's origins, and the
returned environment is usable. -/
theorem Inv.extend {W G Δ names} {en : nbe.Engine} {env env' : nbe.EnvId} {a : nbe.V}
    {envs : alloc.vec.Vec nbe.EnvNode} {ext : table.Table nbe.EnvId} (h : Inv W G Δ names en)
    (hx : StoreExtends (Rd.ofEngine names en)
      (Rd.ofEngine names { en with s := { en.s with envs := envs, extended := ext } }))
    (hok : ExtendedOK (Rd.ofEngine names { en with s := { en.s with envs := envs, extended := ext } }))
    (ready : TableClearable ext)
    (hold : ∀ (i : Nat) x, en.s.envs.val[i]? = some x → envs.val[i]? = some x)
    (hnew : ∀ (i : Nat) x, envs.val[i]? = some x → en.s.envs.val.length ≤ i →
      i = en.s.envs.val.length ∧ i < U32.max - 1 ∧ env'.val = i ∧ x.parent = env ∧ x.value = a ∧
      x.frame = nbe.NONE ∧ x.pruned = nbe.ROOT ∧ x.len ≠ 0#u32)
    (hext : ∀ k e', TableHas ext k e' → TableHas en.s.extended k e' ∨
      (k.val = env.val * 2 ^ 32 + a.val ∧ e' = env'))
    (hret : (∃ k, k.val = env.val * 2 ^ 32 + a.val ∧ TableHas en.s.extended k env') ∨
      env'.val = en.s.envs.val.length)
    (henv : ((Rd.ofEngine names en).envAt env).isSome)
    (ha : ((Rd.ofEngine names en).slotVal a).isSome)
    (huse : G.UsableEnv Δ env) (husa : G.UsableVal Δ a) :
    ∃ G', Inv W G' Δ names { en with s := { en.s with envs := envs, extended := ext } } ∧
      GhostExtends G G' (Rd.ofEngine names en) ∧ G'.scopes = G.scopes ∧ G'.locals = G.locals ∧
      G'.handles.val = G.handles.val ∧ G'.UsableEnv Δ env' ∧
      (G'.handles.env env').Refines ((G.handles.env env).join (G.handles.val a)) := by
  have hlenR : ∀ e, ((Rd.ofEngine names en).envAt e).isSome → e.val < en.s.envs.val.length := by
    intro e he
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp he
    simp only [Rd.envAt, Rd.ofEngine] at hx'
    obtain ⟨n, hn, -⟩ := Option.map_eq_some_iff.mp hx'
    exact (List.getElem?_eq_some_iff.mp hn).1
  have hJ : (G.handles.env env).join (G.handles.val a) |>.Allows Δ := LocalOrigin.join_allows huse husa
  -- the origin of the returned environment
  let o' : LocalOrigin := if env'.val = en.s.envs.val.length then
      (G.handles.env env).join (G.handles.val a) else G.handles.env env'
  let G' := G.withEnv env' o'
  have hGe : ∀ e, ((Rd.ofEngine names en).envAt e).isSome → G'.handles.env e = G.handles.env e := by
    intro e he
    by_cases heq : e = env'
    · subst heq
      have hne : e.val ≠ en.s.envs.val.length := by have := hlenR e he; omega
      simp [G', Ghost.withEnv, o', hne]
    · simp [G', Ghost.withEnv, Function.update_of_ne heq]
  -- the returned environment's origin refines the join
  have hret' : (G'.handles.env env').Refines ((G.handles.env env).join (G.handles.val a)) := by
    by_cases hnw : env'.val = en.s.envs.val.length
    · simp only [G', Ghost.withEnv, Function.update_self, o', hnw, ite_true]
      exact LocalOrigin.Refines.refl _
    · rcases hret with ⟨k, hk, ht⟩ | hlen
      · obtain ⟨parent, value, hkey, -, -, hen', hu⟩ := h.cache.extended k env' ht
        obtain ⟨rfl, rfl⟩ := pack_inj (hk.symm.trans hkey)
        rw [hGe _ hen']; exact hu
      · exact absurd hlen hnw
  have hcache0 : CacheOK W G' (Rd.ofEngine names en) :=
    h.cache.ghost rfl rfl (fun _ _ => rfl) hGe
  have hR' : ∀ (e : nbe.EnvId) node,
      envs.val[e.val]? = some node → ((Rd.ofEngine names en).envAt e).isSome →
      en.s.envs.val[e.val]? = some node := by
    intro e node hn he
    have hl := hlenR e he
    obtain ⟨y, hy⟩ : ∃ y, en.s.envs.val[e.val]? = some y := ⟨_, List.getElem?_eq_getElem hl⟩
    rw [hold _ _ hy] at hn; rw [hy, hn]
  have hnewnode : ∀ (e : nbe.EnvId) node, envs.val[e.val]? = some node →
      (Rd.ofEngine names en).envAt e = none →
      e = env' ∧ env'.val = en.s.envs.val.length ∧ node.parent = env ∧ node.value = a ∧
      node.frame = nbe.NONE ∧ node.pruned = nbe.ROOT ∧ node.len ≠ 0#u32 := by
    intro e node hn hnone
    have hge : en.s.envs.val.length ≤ e.val := by
      by_contra hlt
      simp only [Rd.envAt, Rd.ofEngine] at hnone
      rw [List.getElem?_eq_getElem (by omega)] at hnone
      simp at hnone
    obtain ⟨hi, -, he', hp, hva, hf, hpr, hl⟩ := hnew _ _ hn hge
    exact ⟨UScalar.eq_of_val_eq he'.symm, he'.trans hi, hp, hva, hf, hpr, hl⟩
  have hnewo : env'.val = en.s.envs.val.length →
      G'.handles.env env' = (G.handles.env env).join (G.handles.val a) := by
    intro hnw; simp [G', Ghost.withEnv, o', hnw]
  have hne_env : env ≠ env' ∨ env'.val ≠ en.s.envs.val.length := by
    by_cases hnw : env'.val = en.s.envs.val.length
    · left; intro heq; have := hlenR env henv; rw [heq] at this; omega
    · exact Or.inr hnw
  have hGenv : G'.handles.env env = G.handles.env env := hGe _ henv
  have hbound : envs.val.length ≤ U32.max - 1 := by
    by_cases hle : envs.val.length ≤ en.s.envs.val.length
    · exact hle.trans h.store.bounds.envs
    · have hi : envs.val.length - 1 < envs.val.length := by omega
      obtain ⟨-, hlt, -⟩ := hnew _ _ (List.getElem?_eq_getElem hi) (by omega)
      omega
  have hroot : ((Rd.ofEngine names en).envAt nbe.ROOT).isSome := by
    have hl := hlenR env henv
    simp only [Rd.envAt, Rd.ofEngine, nbe.ROOT]
    rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
  refine ⟨G', ⟨?_, h.current, h.scope, ?_, ⟨hok, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings,
      ⟨h.store.bounds.vals, hbound, h.store.bounds.spines, h.store.bounds.lists⟩, (by
        intro e node hn hf
        by_cases old : e.val < en.s.envs.val.length
        · have ho := List.getElem?_eq_getElem old
          have same := hold _ _ ho
          rw [hn] at same
          cases same
          exact h.store.frameStorage e _ ho hf
        · obtain ⟨_, _, _, _, _, none, _⟩ := hnew _ _ hn (by omega)
          exact (hf none).elim)⟩, ?_, ?_, ?_,
      h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with extended := ready }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩,
    ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ => rfl,
      fun e x he => hGe e (by rw [he]; rfl), fun _ _ _ => rfl⟩,
    rfl, rfl, rfl, hret' Δ hJ, hret'⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer, h.world.known,
      h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  · refine CacheOK.transfer (vals := en.s.vals) (envs := envs) (ext := ext) rfl hcache0 hx
      (fun v slot hs hd => ?_) (fun v slot r hs hm => ?_) (fun v slot r hs hm hst => ?_)
      (fun k e' hk => ?_) (fun e node hn hp => ?_)
    · obtain ⟨a', D, ha', hD, hsc, hu, hev⟩ := hcache0.domains v slot hs hd
      exact ⟨a', D, ha'.mono hx, hD.mono hx, hsc, hu, hev⟩
    · obtain ⟨a', b, ha', hb, hsc, hu, hev⟩ := hcache0.whnf v slot r hs hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc, hu, hev⟩
    · obtain ⟨a', b, ha', hb, hsc, hu, hev⟩ := hcache0.red v slot r hs hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc, hu, hev⟩
    · rcases hext k e' hk with hk | ⟨hkey, rfl⟩
      · obtain ⟨parent, value, hkey, hp, hval, hen, hu⟩ := hcache0.extended k e' hk
        exact ⟨parent, value, hkey, hx.isSome_env hp, hx.isSome_val hval, hx.isSome_env hen, hu⟩
      · refine ⟨env, a, hkey, hx.isSome_env henv, hx.isSome_val ha, ?_, ?_⟩
        · obtain ⟨-, -, node, -, -, hn, -⟩ := hok k e' hk
          rw [hn]; rfl
        · rw [hGenv]; exact hret'
    · by_cases hex : ((Rd.ofEngine names en).envAt e).isSome
      · obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu⟩ := hcache0.pruned e node (hR' e node hn hex) hp
        exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu⟩
      · obtain ⟨-, -, -, -, -, hpr, -⟩ := hnewnode e node hn (by simpa using hex)
        exact absurd hpr hp
  · refine h.handles.envs_grow hx rfl rfl rfl rfl rfl rfl rfl rfl hGe hR' (fun e node hn hnone => ?_) hroot
    obtain ⟨rfl, hlen, hp, hva, hf, -, hl⟩ := hnewnode e node hn hnone
    refine ⟨hf, hl, by rw [hp]; exact hx.isSome_env henv, by rw [hva]; exact hx.isSome_val ha, ?_, ?_⟩
    · rw [hp, hnewo hlen, hGenv]; exact LocalOrigin.Refines.join_left _ _
    · rw [hva, hnewo hlen]; exact LocalOrigin.Refines.join_right huse husa
  · exact ⟨h.termScopes.declarations, fun v val hv hu => h.termScopes.closures v val hv hu, h.termScopes.localHeads⟩

/-- Updating a value slot keeps the allocation bounds. -/
theorem StoreBounds.setVal {s : nbe.Store} (h : StoreBounds s) (i : Std.Usize) (x : nbe.Slot) :
    StoreBounds { s with vals := s.vals.set i x } :=
  ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using h.vals, h.envs, h.spines, h.lists⟩

theorem slotVal_setDom (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (hs : R.s.vals.val[i.val]? = some slot) (dom : Std.U32) (w : nbe.V) :
    Rd.slotVal ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }, R.environment⟩ w =
      R.slotVal w := by
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb, hs]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hw)]

/-- The slots of a store whose slot `i` got a domain memo. -/
theorem slot_setDom {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32} {w : nbe.V} {s' : nbe.Slot}
    (h : (R.s.vals.set i { slot with dom := dom }).val[w.val]? = some s') :
    (w.val = i.val ∧ s' = { slot with dom := dom }) ∨ (w.val ≠ i.val ∧ R.s.vals.val[w.val]? = some s') := by
  simp only [alloc.vec.Vec.set_val_eq] at h
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb] at h
    exact Or.inl ⟨hw, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm hw)] at h
    exact Or.inr ⟨hw, h⟩

/-- Recording a binder's domain, with evidence valid wherever the value is
usable, keeps the cache evidence. -/
theorem CacheOK.setDom {W G} {R : Rd} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32} {a D}
    (h : CacheOK W G R) (ha : ReadsVal R v a) (hd : ReadsVal R dom D)
    (hsc : ScopedBy a.Below D) (hu : UsableBy (G.handles.val v) (G.handles.val dom))
    (hev : DomainEvidence W G.locals (G.handles.val v) a D) :
    CacheOK W G ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }, R.environment⟩ := by
  have hx := StoreExtends.memo R i slot hs dom
  have back : ∀ (w : nbe.V) s', (R.s.vals.set i { slot with dom := dom }).val[w.val]? = some s' →
      (w = v ∧ s' = { slot with dom := dom }) ∨ (w ≠ v ∧ R.s.vals.val[w.val]? = some s') := by
    intro w s' hw
    rcases slot_setDom hs hw with ⟨hwi, rfl⟩ | ⟨hwi, hw⟩
    · exact Or.inl ⟨UScalar.eq_of_val_eq (by omega), rfl⟩
    · exact Or.inr ⟨fun he => hwi (by rw [he, hi]), hw⟩
  have hsv : R.s.vals.val[v.val]? = some slot := hi ▸ hs
  refine CacheOK.transfer (vals := R.s.vals.set i { slot with dom := dom }) (envs := R.s.envs)
    (ext := R.s.extended) rfl h hx (fun w s' hw hne => ?_) (fun w s' r hw hm => ?_)
    (fun w s' r hw hm hst => ?_) (fun k e hk => ?_) (fun e node hn hp => ?_)
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · exact ⟨a, D, ha.mono hx, hd.mono hx, hsc, hu, hev⟩
    · obtain ⟨a', D', ha', hD', hsc', hu', hev'⟩ := h.domains w s' hw hne
      exact ⟨a', D', ha'.mono hx, hD'.mono hx, hsc', hu', hev'⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.whnf w slot r hsv hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.whnf w s' r hw hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
  · rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.red w slot r hsv hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
    · obtain ⟨a', b, ha', hb, hsc', hu', hev'⟩ := h.red w s' r hw hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hu', hev'⟩
  · obtain ⟨parent, value, hkey, hp, hval, hen, hu'⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hp, by rw [slotVal_setDom R i slot hs dom]; exact hval, hen, hu'⟩
  · obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu'⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu'⟩

/-- A memo write keeps handle coherence: the slots keep their values. -/
theorem HandlesOK.setDom {W H} {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32} (h : HandlesOK W H R) :
    HandlesOK W H ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }, R.environment⟩ := by
  have hx := StoreExtends.memo R i slot hs dom
  have hsv := slotVal_setDom R i slot hs dom
  refine ⟨fun w s' hw => ?_, fun e node hn => ?_, fun sp node hne hsp => ?_, h.root, h.empty, h.localHeads.congr hsv rfl, ⟨by rw [hsv]; exact h.unused.1, h.unused.2⟩, h.substRoots⟩
  · have hval : ∃ s0, R.s.vals.val[w.val]? = some s0 ∧ s0.val = s'.val := by
      rcases slot_setDom hs hw with ⟨hwi, rfl⟩ | ⟨_, hw⟩
      · exact ⟨slot, hwi ▸ hs, rfl⟩
      · exact ⟨s', hw, rfl⟩
    obtain ⟨s0, hs0, heq⟩ := hval
    have := h.slots w s0 hs0
    rw [heq] at this
    unfold SlotOrigins at this ⊢
    split at this
    · obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      unfold HeadOrigins at h3 ⊢
      split at h3
      · exact ⟨by rw [hsv]; exact h3.1, h3.2⟩
      · obtain ⟨info, hi', h1, h2, back, origin⟩ := h3
        exact ⟨info, hi', by rw [hsv]; exact h1, h2, by rw [hsv]; exact back, origin⟩
      · trivial
    · exact this
    · exact this
    · exact ⟨by rw [hsv]; exact this.1, this.2⟩
    all_goals trivial
  · obtain ⟨h1, h2⟩ := h.envs e node hn
    refine ⟨fun hf hl => ?_, fun hf fr hfr j w hb hfv => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h1 hf hl
      exact ⟨a1, by rw [hsv]; exact a2, a3, a4⟩
    · obtain ⟨a1, a2⟩ := h2 hf fr hfr j w hb hfv
      exact ⟨by rw [hsv]; exact a1, a2⟩
  · obtain ⟨h1, h2, h3⟩ := h.spines sp node hne hsp
    exact ⟨h1, h2, fun a ha => ⟨by rw [hsv]; exact (h3 a ha).1, (h3 a ha).2⟩⟩

/-- Recording a binder's domain with evidence keeps the invariant. -/
theorem Inv.setDom {W G Δ names} {en : nbe.Engine} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : en.s.vals.val[i.val]? = some slot) {dom : Std.U32} {a D}
    (h : Inv W G Δ names en) (ha : ReadsVal (Rd.ofEngine names en) v a)
    (hd : ReadsVal (Rd.ofEngine names en) dom D) (hsc : ScopedBy a.Below D)
    (hu : UsableBy (G.handles.val v) (G.handles.val dom))
    (hev : DomainEvidence W G.locals (G.handles.val v) a D)
    (bounded : ∀ n, a.LocalPrefix W n → D.LocalPrefix W n) :
    Inv W G Δ names { en with s := { en.s with vals := en.s.vals.set i { slot with dom := dom } } } where
  frame := by
    have hx := StoreExtends.memo (Rd.ofEngine names en) i slot hs dom
    refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro j l hl
      obtain ⟨info, term, ht, hj, hidx, hv, hr, he⟩ := h.frame.locals j l hl
      exact ⟨info, term, ht, hj, hidx, hv, hr.mono hx, he⟩
    · intro j ty value w hw
      obtain ⟨l, hl, hr⟩ := h.frame.created j ty value w hw
      exact ⟨l, hl, hr.mono hx⟩
  current := h.current
  scope := h.scope
  world := by
    refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer, h.world.known,
      h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  store := by
    refine ⟨h.store.extended, fun w n l c sp hw => h.store.classes w n l c sp ?_, h.store.emptySpine,
      h.store.rootEnv.mono (StoreExtends.memo (Rd.ofEngine names en) i slot hs dom), (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, ?_, h.store.bounds.setVal _ _, h.store.frameStorage⟩
    · rw [← slotVal_setDom (Rd.ofEngine names en) i slot hs dom w]
      exact hw
    · intro w e hw
      apply h.store.strings w e
      rw [← slotVal_setDom (Rd.ofEngine names en) i slot hs dom w]
      exact hw
  cache := h.cache.setDom hi hs ha hd hsc hu hev
  handles := h.handles.setDom hs
  termScopes := ⟨h.termScopes.declarations, fun w val hw huw => by
    rw [slotVal_setDom (Rd.ofEngine names en) i slot hs dom] at hw
    exact h.termScopes.closures w val hw huw, fun w lid sp hw huw => by
    rw [slotVal_setDom (Rd.ofEngine names en) i slot hs dom] at hw
    exact h.termScopes.localHeads w lid sp hw huw⟩
  prefixes := h.prefixes.transfer (StoreExtends.memo (Rd.ofEngine names en) i slot hs dom) rfl rfl
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl (funext fun w => slotVal_setDom (Rd.ofEngine names en) i slot hs dom w) rfl rfl
  clearable := { h.clearable with }
  memoPrefixes := h.memoPrefixes.setDom hi hs ⟨a, D, ha, hd, bounded⟩
  localFresh := h.localFresh

/-- The parts of a usable closure are usable: its environment, and the frame's
local context for a term with a local. -/
theorem SlotOrigins.closure_origin {W : World} {H : Handles} {v : nbe.V} {d env b : Std.U32} {Δ : Ctx}
    (h : (H.env env).Refines (H.val v) ∧ (HasFree W d ∨ HasFree W b → H.val v ≠ .independent))
    (hu : (H.val v).Allows Δ) (e : Std.U32) (he : HasFree W e → HasFree W d ∨ HasFree W b) :
    ((H.env env).join (termOrigin W Δ e)).Refines (H.val v) := by
  exact LocalOrigin.Refines.join h.1 (termOrigin_refines hu fun hf => h.2 (he hf))

/-! ## The body of `eval` -/

/-- The generated `eval` meets its contract, given the contracts of the entry
points it dispatches compound and leaf terms to. A bound variable evaluates to
its captured cell, usable wherever the environment is. -/
theorem eval_semantics (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) : EvalSemantics W names (Proof.Core.eval (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms
  dsimp only [Proof.Core.eval, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hW := hinv.world.terms view e n hview hn
  cases Result.ok_injective hview
  split at h
  · rename_i i
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun v hv => ?_⟩
    subst hv
    obtain ⟨⟨a, hc, ha⟩, ho⟩ := lookup_spec (names := names) hinv.handles hr henv
    exact ⟨a, ha, fun k hk => hk.cell hc, ho.trans (LocalOrigin.Refines.join_left _ _),
      fun _ _ _ _ _ => .bound hW hc⟩
  all_goals first
    | exact ih.eval_memo self env e out h G Δ σ hinv henv hb hu hterms
    | exact ih.eval_leaf self env e out h G Δ σ hinv henv hb hu hterms

/-! ## Binder domains -/

/-- The generated `lam_domain` meets its contract: it returns the cached domain,
or the evaluated domain term of a lambda or Π, or a lambda type's stored domain,
which it then records with evidence valid wherever the value is usable. -/
theorem lam_domain_correct (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.lam_domain W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  have hsv : ∃ x, Rd.slotVal (Rd.ofEngine names self) v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨x, hx⟩ := hsv
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hso := hinv.handles.slots v slot hs
  have hcast : (UScalar.cast UScalarTy.Usize v).val = v.val := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.lam_domain, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    cases Result.ok_injective h
    obtain ⟨a', D, ha', hd, hsc, huse, hev⟩ := hinv.cache.domains v slot hs (by simpa using hne)
    rw [Reads.functional ha ha'] at *
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _, ?_⟩
    intro _ hv
    cases hv
    exact ⟨D, hd, hsc, huse, fun Δ'' hc ho _ _ => hev Δ'' hc ho⟩
  · obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
    simp only [hv1, hv2, bind_ok] at h
    have ha0 := ha
    cases ha with
    | @lam _ dom env bt σ hv henv =>
      have hsl : slot.val = .Lam _ _ bt := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      simp only [bind_ok] at h
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      have hco := hso.2
      have hue : G.UsableEnv Δ _ := hco.1 Δ hu
      obtain ⟨G1, Δ1, hg, hfg, hinv1, hs1, hq⟩ := ih.eval self _ _ _ he G Δ _ hinv henv hb hue
          ((hinv.termScopes.closures v _ hv hu).1)
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg, hfg, hinv1, hs1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨D, hr1, hsc1, huse1, hat1⟩ := hq val rfl
        obtain ⟨slot1, hslot1, -⟩ := Option.map_eq_some_iff.mp (hs1.vals v _ hx)
        have hslot1' : self1.s.vals.val[v.val]? = some slot1 := hslot1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hslot1'] at h
        cases h
        have ho := SlotOrigins.closure_origin hco hu _ Or.inl
        have hGv : G1.handles.val v = G.handles.val v := hg.vals v _ hx
        have hat : AtOrigin G1 (G.handles.val v) Δ1 fun Δ'' => Derives W Δ'' (.dom _ D) :=
          (hat1.restrict ho).mono fun _ h => Derives.domLam (b := bt) h
        have huv : UsableBy (G1.handles.val v) (G1.handles.val val) := by
          rw [hGv]; exact huse1.trans ho
        have bounded : ∀ m, (CVal.lam dom σ bt).LocalPrefix W m → D.LocalPrefix W m := by
          intro m keyWithin
          obtain ⟨B, readB, withinB⟩ := (ih.eval_footprint self _ _ _ he G Δ _ hinv henv hb hue
            (hinv.termScopes.closures v _ hv hu).1 m hinv.prefixes keyWithin.1 keyWithin.2.1).2.2 val rfl
          exact Reads.functional readB hr1 ▸ withinB
        have hm := StoreExtends.memo (Rd.ofEngine names self1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hslot1) val
        refine ⟨G1, Δ1, hg, hfg,
          hinv1.setDom (slot := slot1) hcast (by rw [hcast]; exact hslot1) (ha0.mono hs1) hr1 hsc1
            huv (by rw [hGv]; exact hat.evidence trivial) bounded,
          hs1.trans (hm.issued (EvaluatorIssuance.of_eq rfl rfl rfl rfl
            (funext fun w => slotVal_setDom _ _ _ (by rw [hcast]; assumption) _ w) rfl rfl)), ?_⟩
        intro _ hv
        cases hv
        exact ⟨D, hr1.mono hm, hsc1, by rw [← hGv]; exact huv, hat⟩
    | @pi _ dom env bt σ hv henv =>
      have hsl : slot.val = .Pi _ _ bt := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      simp only [bind_ok] at h
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      have hco := hso.2
      have hue : G.UsableEnv Δ _ := hco.1 Δ hu
      obtain ⟨G1, Δ1, hg, hfg, hinv1, hs1, hq⟩ := ih.eval self _ _ _ he G Δ _ hinv henv hb hue
          ((hinv.termScopes.closures v _ hv hu).1)
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg, hfg, hinv1, hs1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨D, hr1, hsc1, huse1, hat1⟩ := hq val rfl
        obtain ⟨slot1, hslot1, -⟩ := Option.map_eq_some_iff.mp (hs1.vals v _ hx)
        have hslot1' : self1.s.vals.val[v.val]? = some slot1 := hslot1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hslot1'] at h
        cases h
        have ho := SlotOrigins.closure_origin hco hu _ Or.inl
        have hGv : G1.handles.val v = G.handles.val v := hg.vals v _ hx
        have hat : AtOrigin G1 (G.handles.val v) Δ1 fun Δ'' => Derives W Δ'' (.dom _ D) :=
          (hat1.restrict ho).mono fun _ h => Derives.domPi (b := bt) h
        have huv : UsableBy (G1.handles.val v) (G1.handles.val val) := by
          rw [hGv]; exact huse1.trans ho
        have bounded : ∀ m, (CVal.pi dom σ bt).LocalPrefix W m → D.LocalPrefix W m := by
          intro m keyWithin
          obtain ⟨B, readB, withinB⟩ := (ih.eval_footprint self _ _ _ he G Δ _ hinv henv hb hue
            (hinv.termScopes.closures v _ hv hu).1 m hinv.prefixes keyWithin.1 keyWithin.2.1).2.2 val rfl
          exact Reads.functional readB hr1 ▸ withinB
        have hm := StoreExtends.memo (Rd.ofEngine names self1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hslot1) val
        refine ⟨G1, Δ1, hg, hfg,
          hinv1.setDom (slot := slot1) hcast (by rw [hcast]; exact hslot1) (ha0.mono hs1) hr1 hsc1
            huv (by rw [hGv]; exact hat.evidence trivial) bounded,
          hs1.trans (hm.issued (EvaluatorIssuance.of_eq rfl rfl rfl rfl
            (funext fun w => slotVal_setDom _ _ _ (by rw [hcast]; assumption) _ w) rfl rfl)), ?_⟩
        intro _ hv
        cases hv
        exact ⟨D, hr1.mono hm, hsc1, by rw [← hGv]; exact huv, hat⟩
    | @lamType _ dv _ _ _ _ hv hd henv =>
      have hsl : slot.val = .LamType dv _ _ := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      have hs' : self.s.vals.val[v.val]? = some slot := hs
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs'] at h
      cases h
      have hm := StoreExtends.memo (Rd.ofEngine names self) (UScalar.cast .Usize v) slot
        (by rw [hcast]; exact hs) dv
      refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
        hinv.setDom (slot := slot) hcast (by rw [hcast]; exact hs) ha0 hd (fun k hk => hk.1)
          hso.2.1 (fun _ _ _ => .domLamType) (fun _ keyWithin => keyWithin.1),
        hm.issued (EvaluatorIssuance.of_eq rfl rfl rfl rfl
          (funext fun w => slotVal_setDom _ _ _ (by rw [hcast]; assumption) _ w) rfl rfl), ?_⟩
      intro _ hv
      cases hv
      exact ⟨_, hd.mono hm, fun k hk => hk.1, hso.2.1, fun _ _ _ _ _ => .domLamType⟩
    | neutral hv | sort hv | nat hv | str hv | unused hv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp at h

/-! ## Delayed instantiation -/

/-- Successful forcing of a lambda's type is exactly the suspended infer-only
inference of its body under the captured environment pushed with the actual
argument's code, usable wherever the type and the argument are. -/
theorem instantiate_lamType_exact {W names} {fs : Proof.Core.Functions} (ih : CoreSpec W names fs)
    {G Δ} {self : nbe.Engine} {p a : nbe.V} {d σ b ca} (hinv : Inv W G Δ names self)
    (hp : ReadsVal (Rd.ofEngine names self) p (.lamType d σ b))
    (ha : ReadsVal (Rd.ofEngine names self) a ca) (hσ : σ.Below Δ.depth) (hca : ca.Below Δ.depth)
    (hup : G.UsableVal Δ p) (hua : G.UsableVal Δ a)
    {out} (h : Proof.Core.instantiate (Proof.Core.body fs) self p a = ok out) :
    EnginePost W names G Δ self out
      (fun Δ' G' => ValOut (fun k => σ.Below k ∧ ca.Below k) (G.pairOrigin p a)
        (fun Δ'' τ => InstD W Δ'' (.lamType d σ b) ca τ) Δ' G') := by
  cases hp with
  | @lamType _ dv envId _ _ _ hv _ henv =>
    obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
    have hso := hinv.handles.slots p slot hs
    rw [hsl] at hso
    obtain ⟨-, -, -, hco, hfree⟩ := hso
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at h
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at h
    obtain ⟨⟨env2, self1⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
      extend_spec names self _ a env2 self1 σ ca hinv.store.extended hx henv ha
    obtain ⟨G1, hinv1, hg1, hscopes1, hlocals1, hval1, huse1, href1⟩ :=
      hinv.extend hs1 hok1 ((extend_clearable hinv.clearable hx).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) (hco Δ hup) hua
    obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
      ih.infer _ false env2 b out h G1 Δ (σ.push ca) hinv1 hr1 (hσ.push hca) huse1 (hinv.termScopes.closures p _ hv hup)
    refine ⟨G', Δ', hg1.trans hg hs1, hfg, hinv', (hs1.issued (EvaluatorIssuance.of_eq rfl rfl hscopes1 hlocals1 rfl hval1 rfl)).trans hs2, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hu, hat⟩ := hq t ht
    have hpair : ((G.handles.env envId).join (G.handles.val a)).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (hco.trans (LocalOrigin.Refines.join_left _ _))
        (LocalOrigin.Refines.join_right hup hua)
    have ho : (G1.termOrigin W Δ env2 b).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (href1.trans hpair)
        ((termOrigin_refines hup hfree).trans (LocalOrigin.Refines.join_left _ _))
    exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), hu.trans ho,
      (hat.restrict ho).mono fun _ hi => .instLamType (by simpa using hi)⟩

end Kernel.Proof.Nbe
