import Proof.Nbe.NeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- For scoped terms the evaluator's local gate detects precisely the world's free nodes. -/
theorem has_free_scoped {W names G Δ self view e b}
    (hm : NeedsBE.FreeMetadataSpec W names) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (hs : TermScoped W Δ.termLocals.length e)
    (hb : nbe.View.has_free view e = ok b) : (b = true ↔ HasFree W e) := by
  have hl : view.locals.val = Δ.termLocals := by
    cases Result.ok_injective hv
    simpa [alloc.vec.Vec.deref] using hi.frame.termLocals.symm
  unfold nbe.View.has_free at hb
  obtain ⟨empty, he, hb⟩ := bind_eq_ok hb
  have hempty : empty = decide (Δ.termLocals = []) := by
    simpa [core.slice.Slice.is_empty, hl] using (Result.ok_injective he).symm
  subst empty
  split at hb
  · rename_i hnil
    have hn : Δ.termLocals = [] := of_decide_eq_true hnil
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, false_iff]
    intro hf
    have hp := hs.has_free hf
    simp [hn] at hp
  · obtain ⟨count, hc, hb⟩ := bind_eq_ok hb
    cases Result.ok_injective hb
    simpa only [decide_eq_true_eq, UScalar.lt_equiv, show (0#u32 : U32).val = 0 from rfl] using hm hi hv hc

end Kernel.Proof.Nbe
