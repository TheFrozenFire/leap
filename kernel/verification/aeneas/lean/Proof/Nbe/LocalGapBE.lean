import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A local type evaluated below its own index cannot populate that index's lazy local entry. -/
theorem Inv.local_absent_of_footprint {W G G' Δ Δ' names self self'}
    (h : Inv W G Δ names self) (h' : Inv W G' Δ' names self') (hf : FrameGrows Δ Δ')
    (i : U32) (ty : U32) (value : Option U32)
    (ht : self.locals.val[i.val]? = some (ty, value))
    (hmiss : Model.FiniteMap.lookup self.s.local_ids.contents (self.s.context, i, ty, value) = none)
    (hfoot : LocalFootprint i.val self self') : Δ'.locals i.val = none := by
  have hlocals : self'.locals.val = self.locals.val :=
    h'.frame.termLocals.symm.trans (hf.termLocals.trans h.frame.termLocals)
  have hcontext : self'.s.context = self.s.context := by
    apply UScalar.eq_of_val_eq
    exact h'.frame.context.symm.trans (hf.context.trans h.frame.context)
  cases hl : Δ'.locals i.val with
  | none => rfl
  | some l =>
    obtain ⟨ty', v, ht', hrecord⟩ := h'.frame.recorded i l hl
    rw [hlocals, ht] at ht'
    obtain ⟨rfl, hval⟩ := Prod.mk.inj (Option.some.inj ht')
    rw [← hval, hcontext, hfoot _ _ _ _ (Nat.le_refl _), hmiss] at hrecord
    cases hrecord

end Kernel.Proof.Nbe
