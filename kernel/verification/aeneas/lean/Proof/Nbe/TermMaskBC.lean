import Proof.Nbe.TermMetadataBE
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

private theorem joinMask_parts {a b : BitVec 64} {i : Nat}
    (h : Terms.joinMask a b ≠ -1) (hb : (Terms.joinMask a b).getLsbD i = false) :
    a ≠ -1 ∧ b ≠ -1 ∧ a.getLsbD i = false ∧ b.getLsbD i = false := by
  have ha : a ≠ -1 := by intro he; simp [Terms.joinMask, he] at h
  have hc : b ≠ -1 := by intro he; simp [Terms.joinMask, he] at h
  simp only [Terms.joinMask, ite_eq_right (not_or_intro ha hc), BitVec.getLsbD_or,
    Bool.or_eq_false_iff] at hb
  exact ⟨ha, hc, hb⟩

private theorem underMask_parts {a : BitVec 64} {i : Nat}
    (h : Terms.underMask a ≠ -1) (hb : (Terms.underMask a).getLsbD i = false) :
    a ≠ -1 ∧ a.getLsbD (i + 1) = false := by
  have ha : a ≠ -1 := by intro he; simp [Terms.underMask, he] at h
  simp only [Terms.underMask, ite_eq_right ha, BitVec.getLsbD_ushiftRight, Nat.add_comm 1] at hb
  exact ⟨ha, hb⟩

/-- A nonsaturated stored mask certifies avoidance of each omitted de Bruijn index. -/
theorem Inv.avoids_of_mask {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env locals e x) :
    ∀ i, Terms.storedMask x ≠ -1 → (Terms.storedMask x).getLsbD i = false → Avoids W e i := by
  induction read with
  | @bound e j hn =>
    intro i hs hb
    refine .bound (hi.worldNode hn) ?_
    intro he
    have hj : j.val < 64 := by
      by_contra h
      simp [Terms.storedMask, h] at hs
    simp [Terms.storedMask, hj, ← he] at hb
  | free hn _ => exact fun _ _ _ => .free (hi.worldNode hn)
  | sort hn _ => exact fun _ _ _ => .sort (hi.worldNode hn)
  | const hn _ _ => exact fun _ _ _ => .const (hi.worldNode hn)
  | nat hn _ => exact fun _ _ _ => .nat (hi.worldNode hn)
  | str hn => exact fun _ _ _ => .str (hi.worldNode hn)
  | app hn hf ha ihf iha =>
    intro i hs hb
    obtain ⟨hf, ha, hfb, hab⟩ := joinMask_parts hs hb
    exact .app (hi.worldNode hn) (ihf i hf hfb) (iha i ha hab)
  | lam hn ha hb iha ihb =>
    intro i hs hb
    obtain ⟨ha, hb, hab, hbb⟩ := joinMask_parts hs hb
    obtain ⟨hb, hbb⟩ := underMask_parts hb hbb
    exact .lam (hi.worldNode hn) (iha i ha hab) (ihb (i + 1) hb hbb)
  | pi hn ha hb iha ihb =>
    intro i hs hb
    obtain ⟨ha, hb, hab, hbb⟩ := joinMask_parts hs hb
    obtain ⟨hb, hbb⟩ := underMask_parts hb hbb
    exact .pi (hi.worldNode hn) (iha i ha hab) (ihb (i + 1) hb hbb)
  | letE hn ha hv hb iha ihv ihb =>
    intro i hs hb
    obtain ⟨hav, hb, havb, hbb⟩ := joinMask_parts hs hb
    obtain ⟨ha, hv, hab, hvb⟩ := joinMask_parts hav havb
    obtain ⟨hb, hbb⟩ := underMask_parts hb hbb
    exact .letE (hi.worldNode hn) (iha i ha hab) (ihv i hv hvb) (ihb (i + 1) hb hbb)
  | proj hn _ ha iha =>
    exact fun i hs hb => .proj (hi.worldNode hn) (iha i hs hb)

/-- Exact term metadata supplies the soundness of every nonsaturated variable mask. -/
theorem NeedsBC.maskSound_of_inv {W G Δ names self} (hi : Inv W G Δ names self) :
    NeedsBC.MaskSound W self := by
  intro view e mask hv _ hc hs i hb
  cases Result.ok_injective hv
  unfold nbe.View.mask at hc
  obtain ⟨m, hm, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  obtain ⟨locals, wf, nodes, metas, source, _⟩ := hi.termStore
  have hmeta := view_meta_stored wf.metas metas hm
  have he : e.val < (Spec.arenaData self.t.scope.nodes).length := by
    rw [wf.lengths]
    exact (List.getElem?_eq_some_iff.mp hmeta).1
  obtain ⟨x, hx⟩ := wf.reads e _ (List.getElem?_eq_getElem he)
  have mask := (wf.metadata e x m hx hmeta).mask
  apply hi.avoids_of_mask hx i
  · intro he
    apply hs
    apply UScalar.eq_of_val_eq
    have same : m.mask.bv = scope_backend.ALL_VARIABLES.bv := by
      rw [mask, he, Terms.all_variables_bv]
    exact congrArg BitVec.toNat same
  · rw [← mask]
    exact hb

end Kernel.Proof.Nbe
