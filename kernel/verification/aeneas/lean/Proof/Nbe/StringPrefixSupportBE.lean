import Proof.Nbe.StringSupportBE
import Proof.Nbe.ApplyFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A prefix-bounded handle gives the same bound to every one of its code readings. -/
theorem PrefixValReads.code {W n R v a} (h : PrefixValReads W n R v) (ha : ReadsVal R v a) :
    a.LocalPrefix W n := by
  obtain ⟨b, hb, hp⟩ := h
  exact Reads.functional hb ha ▸ hp

/-- Named constants have empty local footprints and contain no reachable term-level local. -/
theorem named_footprint {W names G Δ self n levels v self' us bound}
    (hnamed : NeedsBE.NamedSpec W names) (hnamedfp : NeedsBE.NamedFootprintSpec)
    (hinv : Inv W G Δ names self) (hnm : ∃ nm, Spec.CNameReads self.env n nm)
    (hus : List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us)
    (h : nbe.Engine.named self n levels = ok (v, self')) :
    PrefixPost W names bound self (.Ok v, self') := by
  obtain ⟨G', Δ', hg, hf, hi, hx, hq⟩ := hnamed _ _ _ _ _ h G Δ us hinv hnm hus
  obtain ⟨a, ha, hc, ho, c, hfit, rfl⟩ := hq v rfl
  exact ⟨(hnamedfp _ _ _ _ _ h).mono (Nat.zero_le bound), hi.prefixes,
    fun w hw => by cases hw; exact ⟨_, ha, trivial, trivial⟩⟩

/-- Closed-handle application preserves the common local prefix of its arguments. -/
theorem closed_apply_footprint {W names fs} (ih : CoreSpec W names fs)
    {self f arg out G Δ o bound}
    (hinv : Inv W G Δ names self)
    (hf : ClosedHandle G (Rd.ofEngine names self) o f)
    (ha : ClosedHandle G (Rd.ofEngine names self) o arg) (huo : o.Allows Δ)
    (hfp : PrefixValReads W bound (Rd.ofEngine names self) f)
    (hap : PrefixValReads W bound (Rd.ofEngine names self) arg)
    (h : Proof.Core.apply fs self f arg = ok out) : PrefixPost W names bound self out :=
  ih.apply_footprint self f arg out h G Δ hf.code ha.code hinv hf.reads ha.reads (hf.closed _) (ha.closed _)
    (hf.origin _ huo) (ha.origin _ huo) bound hinv.prefixes (hfp.code hf.reads) (hap.code ha.reads)

end Kernel.Proof.Nbe
