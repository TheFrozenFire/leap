import Proof.Nbe.MemoPrefixDefs
import Proof.Nbe.TermRoots
import Proof.Nbe.Phases

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- A memo's prefix certificate persists across world growth when its syntax roots are occupied. -/
theorem MemoValuePrefix.world {W W' R Δ v t} (h : MemoValuePrefix W R v t)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    MemoValuePrefix W' R v t := by
  obtain ⟨a, b, ha, hb, bound⟩ := h
  exact ⟨a, b, ha, hb, fun n hp =>
    (bound n (hp.source growth)).replay growth closed (hb.termRoots roots)⟩

/-- An inference memo's prefix certificate persists across world growth. -/
theorem MemoTermPrefix.world {W W' R Δ key t} (h : MemoTermPrefix W R key t)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    MemoTermPrefix W' R key t := by
  obtain ⟨env, e, σ, b, hk, hσ, hb, bound⟩ := h
  exact ⟨env, e, σ, b, hk, hσ, hb, fun n term hp =>
    (bound n (term.source growth) (hp.source growth)).replay growth closed (hb.termRoots roots)⟩

/-- Occupied syntax roots suffice to carry every memo's prefix certificates to an extended world. -/
theorem MemoPrefixes.world {W W' R Δ} (h : MemoPrefixes W R)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    MemoPrefixes W' R where
  types := fun v t ht => (h.types v t ht).world growth closed roots
  infer := fun key t scope ht => (h.infer key t scope ht).world growth closed roots
  domains := fun v slot hs hn => (h.domains v slot hs hn).world growth closed roots
  whnf := fun v slot r hs hm => (h.whnf v slot r hs hm).world growth closed roots
  red := fun v slot r hs hm hn => (h.red v slot r hs hm hn).world growth closed roots
  checked := fun key t ht => by
    obtain ⟨v, scope, hk, bound⟩ := h.checked key t ht
    exact ⟨v, scope, hk, bound.world growth closed roots⟩

/-- Occupied syntax roots carry domain certificates through world extension. -/
theorem DomainPrefixes.world {W W' R Δ} (h : DomainPrefixes W R)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    DomainPrefixes W' R := by
  intro v slot stored set
  exact (h v slot stored set).world growth closed roots

/-- Empty memos establish all prefix bounds independently of the world. -/
theorem MemoPrefixes.of_reset {W R} (empty : CachesEmpty R) : MemoPrefixes W R where
  types := fun v t hit => by rw [empty.types v] at hit; cases hit
  infer := fun key t scope hit => (empty.infer key (t, scope) hit).elim
  checked := fun key t hit => (empty.checked key t hit).elim
  domains := fun v slot hs hn => (hn (empty.memos v slot hs).1).elim
  whnf := fun v slot r hs hm => by simp [Memo, (empty.memos v slot hs).2.1] at hm
  red := fun v slot r hs hm _ => by simp [Memo, (empty.memos v slot hs).2.2] at hm

/-- Reset domain memos establish the invariant's replay certificates. -/
theorem DomainPrefixes.of_reset {W R} (empty : CachesEmpty R) : DomainPrefixes W R := by
  intro v slot stored set
  exact (set (empty.memos v slot stored).1).elim

end Kernel.Proof.Nbe
