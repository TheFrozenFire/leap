import Proof.Nbe.AllocationBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Cache evidence persists when locals grow and existing handles keep their origins. -/
theorem CacheOK.grow {W G G'} {R : Rd} (h : CacheOK W G R) (hs : G'.scopes = G.scopes)
    (hl : LocalTable.Grows G.locals G'.locals)
    (hv : ∀ v, (R.slotVal v).isSome → G'.handles.val v = G.handles.val v)
    (he : ∀ e, (R.envAt e).isSome → G'.handles.env e = G.handles.env e) : CacheOK W G' R := by
  have hsc : ∀ s ps, G.scopes s = some ps → G'.scopes s = some ps := fun _ _ h => hs ▸ h
  have sev := fun {o stamp f} (h : ScopedEvidence W G o stamp f) => h.grow hsc hl
  have vsev := fun {o stamp a τ} (h : ScopedValueTypingEvidence W G.locals G.scopes o stamp a τ) => h.grow (G := G) (G' := G') hsc hl
  have iev := fun {o stamp σ e τ} (h : InferEvidence W G o stamp σ e τ) => h.grow hsc hl
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hsc, hu, hd⟩ := h.types v t ht
    refine ⟨a, τ, ha, hτ, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hτ.isSome]; exact hu
    · rw [hv _ ha.isSome]; exact hd.grow hl
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, hen, hτ, hsc, hu, hev⟩ := h.infer k t stamp ht
    refine ⟨env, e, σ, τ, hk, hen, hτ, hsc, ?_, ?_⟩
    · rw [he _ hen.isSome, hv _ hτ.isSome]; exact hu
    · rw [he _ hen.isSome]; exact iev hev
  eval := fun k v ht => by
    obtain ⟨env, e, σ, a, hk, hen, ha, hsc, hu, hev⟩ := h.eval k v ht
    refine ⟨env, e, σ, a, hk, hen, ha, hsc, ?_, ?_⟩
    · rw [he _ hen.isSome, hv _ ha.isSome]; exact hu
    · rw [he _ hen.isSome]; exact hev.grow hl
  domains := fun v slot hsl hd => by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains v slot hsl hd
    refine ⟨a, D, ha, hD, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hD.isSome]; exact hu
    · rw [hv _ ha.isSome]; exact hev.grow hl
  whnf := fun v slot r hsl hm => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hsl hm
    refine ⟨a, b, ha, hb, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hb.isSome]; exact hu
    · rw [hv _ ha.isSome]; exact hev.grow hl
  red := fun v slot r hsl hm hst => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hsl hm hst
    refine ⟨a, b, ha, hb, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hb.isSome]; exact hu
    · rw [hv _ ha.isSome]; exact hev.grow hl
  equal := fun i hi k hk => by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    refine ⟨x, y, a, b, hkey, ha, hb, ?_⟩
    rw [hv _ ha.isSome, hv _ hb.isSome]; exact hev.grow hl
  checked := fun k t hk => by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hsc, hu, hev⟩ := h.checked k t hk
    refine ⟨v, sc, a, τ, hkey, ha, hτ, hsc, ?_, ?_⟩
    · rw [hv _ ha.isSome, hv _ hτ.isSome]; exact hu
    · rw [hv _ ha.isSome]; exact vsev hev
  props := fun v b hp => by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha, by rw [hv _ ha.isSome]; exact hev.grow hl⟩
  constTypes := fun n l t ht => by
    obtain ⟨us, τ, hus, hτ, hsc, hi, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hus, hτ, hsc, by rw [hv _ hτ.isSome]; exact hi, hev.grow hl⟩
  unfolded := fun n l t ht => by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hsf, hlen, hi, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hsf, hlen,
      by rw [hv _ ha.isSome]; exact hi, hev.grow hl⟩
  rules := fun recursor rhs l t ht => by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hlen, ha, hb, hi, hev⟩ :=
      h.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hlen, ha, hb,
      by rw [hv _ ha.isSome]; exact hi, hev.grow hl⟩
  native := h.native
  signatures := fun n sig i hsg hi =>
    ⟨fun hb => ((h.signatures n sig i hsg hi).1 hb).grow hl, (h.signatures n sig i hsg hi).2⟩
  consts := fun k v hk => by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := h.consts k v hk
    exact ⟨subst, e, f, a, hkey, hf, ha, hb, by rw [hv _ ha.isSome]; exact hi, fun σ hσ => (hev σ hσ).grow hl⟩
  literals := fun e v hlit => by
    obtain ⟨a, ha, hb, hi, hev⟩ := h.literals e v hlit
    exact ⟨a, ha, hb, by rw [hv _ ha.isSome]; exact hi, fun σ => (hev σ).grow hl⟩
  constInfer := fun k t l checked hk => by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hls, hτ, hb, hi, hct, hev⟩ :=
      h.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hls, hτ, hb,
      by rw [hv _ hτ.isSome]; exact hi, hct.grow hl, fun σ hσ => iev (hev σ hσ)⟩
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


end Kernel.Proof.Nbe
