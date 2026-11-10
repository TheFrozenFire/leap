import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-! Facts that read a world only through its term nodes hold in every world with the same nodes. -/

variable {W W' : World}

theorem FreeIn.congr (h : W'.node = W.node) {e i} (hf : FreeIn W e i) : FreeIn W' e i := by
  induction hf with
  | here hn => exact .here (by rw [h]; exact hn)
  | sub hn hc _ ih => exact .sub (by rw [h]; exact hn) hc ih

theorem TermScoped.congr (h : W'.node = W.node) {n e} (hs : TermScoped W n e) : TermScoped W' n e :=
  fun i hi => hs i (hi.congr h.symm)

theorem HasFree.congr (h : W'.node = W.node) {e} (hf : HasFree W e) : HasFree W' e := by
  induction hf with
  | free hn => exact .free (by rw [h]; exact hn)
  | sub hn hc _ ih => exact .sub (by rw [h]; exact hn) hc ih

theorem SlotTermScoped.congr (h : W'.node = W.node) {n} :
    ∀ {val : nbe.Val}, SlotTermScoped W n val → SlotTermScoped W' n val
  | .Lam .., ⟨hd, hb⟩ | .Pi .., ⟨hd, hb⟩ => ⟨hd.congr h, hb.congr h⟩
  | .LamType .., hb => TermScoped.congr h hb
  | .Unused, _ | .Sort _, _ | .Nat _, _ | .Str _, _ | .Neutral .., _ => trivial

theorem SlotOrigins.congr (h : W'.node = W.node) {H R v} :
    ∀ {val : nbe.Val}, SlotOrigins W H R v val → SlotOrigins W' H R v val
  | .Lam .., ⟨he, hr, hf⟩ | .Pi .., ⟨he, hr, hf⟩ =>
    ⟨he, hr, fun hfree => hf (hfree.imp (HasFree.congr h.symm) (HasFree.congr h.symm))⟩
  | .LamType .., ⟨hd, hr, he, hr', hf⟩ => ⟨hd, hr, he, hr', fun hfree => hf (hfree.congr h.symm)⟩
  | .Unused, _ | .Sort _, _ | .Nat _, _ | .Str _, _ => trivial
  | .Neutral .., hs => hs

mutual
theorem CVal.LocalPrefix.congr (h : W'.node = W.node) {n} : ∀ {a : CVal}, a.LocalPrefix W n → a.LocalPrefix W' n
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.LocalPrefix.congr h hh, CElim.LocalPrefixAll.congr h hs⟩
  | .lam _ _ _, ⟨hd, hσ, hb⟩ => ⟨hd.congr h, CEnv.LocalPrefix.congr h hσ, hb.congr h⟩
  | .pi _ _ _, ⟨hd, hσ, hb⟩ => ⟨hd.congr h, CEnv.LocalPrefix.congr h hσ, hb.congr h⟩
  | .lamType _ _ _, ⟨hd, hσ, hb⟩ => ⟨CVal.LocalPrefix.congr h hd, CEnv.LocalPrefix.congr h hσ, hb.congr h⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial

theorem CHead.LocalPrefix.congr (h : W'.node = W.node) {n} : ∀ {hd : CHead}, hd.LocalPrefix W n → hd.LocalPrefix W' n
  | .rigid _ _, hr => CVal.LocalPrefix.congr h hr
  | .loc _ _ _ _, ⟨hi, ht, hv⟩ => ⟨hi, CVal.LocalPrefix.congr h ht, fun e he => (hv e he).congr h⟩
  | .const .., _ => trivial

theorem CElim.LocalPrefixAll.congr (h : W'.node = W.node) {n} : ∀ {es : List CElim},
    CElim.LocalPrefixAll W n es → CElim.LocalPrefixAll W' n es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.congr h ha, CElim.LocalPrefixAll.congr h hs⟩
  | .proj .. :: es, hs => CElim.LocalPrefixAll.congr (es := es) h hs

theorem CEnv.LocalPrefix.congr (h : W'.node = W.node) {n} : ∀ {σ : CEnv}, σ.LocalPrefix W n → σ.LocalPrefix W' n
  | .mk _ _, hσ => CEnv.LocalPrefixCells.congr h hσ

theorem CEnv.LocalPrefixCells.congr (h : W'.node = W.node) {n} : ∀ {cells : List (Option CVal)},
    CEnv.LocalPrefixCells W n cells → CEnv.LocalPrefixCells W' n cells
  | [], _ => trivial
  | none :: cs, hs => CEnv.LocalPrefixCells.congr (cells := cs) h hs
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.congr h ha, CEnv.LocalPrefixCells.congr h hs⟩
end

theorem HandlesOK.congr (h : W'.node = W.node) {H R} (hh : HandlesOK W H R) : HandlesOK W' H R :=
  ⟨fun v slot hs => (hh.slots v slot hs).congr h, hh.envs, hh.spines, hh.root, hh.empty, hh.localHeads, hh.unused, hh.substRoots⟩

theorem FrameTermScopes.congr (h : W'.node = W.node) {G Δ R} (ht : FrameTermScopes W G Δ R) :
    FrameTermScopes W' G Δ R :=
  ⟨fun i ty value hi => ⟨(ht.declarations i ty value hi).1.congr h,
      fun e he => ((ht.declarations i ty value hi).2 e he).congr h⟩,
    fun v val hv hu => (ht.closures v val hv hu).congr h, ht.localHeads⟩

theorem StorePrefixInv.congr (h : W'.node = W.node) {R} (hp : StorePrefixInv W R) : StorePrefixInv W' R := by
  refine ⟨fun id info hi => ?_, fun key v hk => ?_⟩
  · obtain ⟨a, hr, hc, hl, hv⟩ := hp.locals id info hi
    exact ⟨a, hr, hc, CVal.LocalPrefix.congr h hl, fun e he => (hv e he).congr h⟩
  · obtain ⟨env, e, σ, a, hkey, hσ, ha, himp⟩ := hp.eval key v hk
    exact ⟨env, e, σ, a, hkey, hσ, ha, fun n he hs => CVal.LocalPrefix.congr h
      (himp n (he.congr h.symm) (CEnv.LocalPrefix.congr h.symm hs))⟩

/-- Identical source nodes preserve every domain memo's prefix certificate. -/
theorem DomainPrefixes.congr {R} (hp : DomainPrefixes W R) (same : W'.node = W.node) :
    DomainPrefixes W' R := by
  intro v slot stored set
  obtain ⟨a, D, ha, hD, bounded⟩ := hp v slot stored set
  exact ⟨a, D, ha, hD, fun n within =>
    CVal.LocalPrefix.congr same (bounded n (CVal.LocalPrefix.congr same.symm within))⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- Identical source nodes preserve all memo-prefix certificates. -/
theorem MemoPrefixes.congr {W W' R} (hp : MemoPrefixes W R) (same : W'.node = W.node) :
    MemoPrefixes W' R := by
  have value : ∀ {v t}, MemoValuePrefix W R v t → MemoValuePrefix W' R v t := by
    rintro v t ⟨a, b, ha, hb, bound⟩
    exact ⟨a, b, ha, hb, fun n within =>
      CVal.LocalPrefix.congr same (bound n (CVal.LocalPrefix.congr same.symm within))⟩
  refine ⟨fun v t hit => value (hp.types v t hit), ?_,
    fun v slot hs hn => value (hp.domains v slot hs hn),
    fun v slot r hs hm => value (hp.whnf v slot r hs hm),
    fun v slot r hs hm hn => value (hp.red v slot r hs hm hn), ?_⟩
  · intro key t scope hit
    obtain ⟨env, e, σ, b, packed, read, result, bound⟩ := hp.infer key t scope hit
    exact ⟨env, e, σ, b, packed, read, result, fun n term within =>
      CVal.LocalPrefix.congr same (bound n (term.congr same.symm)
        (CEnv.LocalPrefix.congr same.symm within))⟩
  · intro key t hit
    obtain ⟨v, scope, packed, bound⟩ := hp.checked key t hit
    exact ⟨v, scope, packed, value bound⟩

end Kernel.Proof.Nbe
