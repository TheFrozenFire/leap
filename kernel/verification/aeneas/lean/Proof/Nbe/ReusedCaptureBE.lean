import Proof.Nbe.CaptureAppendBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A represented frame's mask fits its stored addressing width. -/
theorem EnvRep.frame_bound {R env σ node fr}
    (h : EnvRep R env σ) (raw : R.envAt env = some node) (framed : node.frame ≠ nbe.NONE)
    (frame : R.s.frames.val[node.frame.val]? = some fr) : fr.mask.val < 2^node.len.val := by
  cases h with
  | root hn hf hl hs => cases raw.symm.trans hn; exact (framed hf).elim
  | cons hn hf hl hs hv hp => cases raw.symm.trans hn; exact (framed hf).elim
  | frame hn hf hfr hb hs hl hn hv hr =>
    cases raw.symm.trans hn
    cases frame.symm.trans hfr
    exact hb

/-- Every unselected position of a represented frame is absent. -/
theorem EnvRep.frame_absent {R env σ node fr i}
    (h : EnvRep R env σ) (raw : R.envAt env = some node) (framed : node.frame ≠ nbe.NONE)
    (frame : R.s.frames.val[node.frame.val]? = some fr) (bit : fr.mask.val.testBit i = false) :
    σ.cell i = none := by
  cases h with
  | root hn hf hl hs => cases raw.symm.trans hn; exact (framed hf).elim
  | cons hn hf hl hs hv hp => cases raw.symm.trans hn; exact (framed hf).elim
  | @frame _ _ fr0 f cells hn hf hfr hb hs hl hnone hv hr =>
    cases raw.symm.trans hn
    cases frame.symm.trans hfr
    by_cases lt : i < cells.length
    · have hc := (hnone i lt).mpr bit
      exact Option.join_eq_none_iff.mpr (Or.inr hc)
    · simp [CEnv.cell, CEnv.cells, List.getElem?_eq_none (by omega : cells.length ≤ i)]

/-- Reusing a frame with the same concrete captures certifies its exact restriction and inherited origin. -/
theorem reused_capture {W G Δ names self env σ target node fr width mask copied}
    (h : Inv W G Δ names self) (source : EnvRep (Rd.ofEngine names self) env σ)
    (copy : List.Forall₂ (EnvCell (Rd.ofEngine names self) env) (maskIndices width mask) copied)
    (raw : (Rd.ofEngine names self).envAt target = some node)
    (framed : node.frame ≠ nbe.NONE) (frame : self.s.frames.val[node.frame.val]? = some fr)
    (targetRead : EnvRep (Rd.ofEngine names self) target (CEnv.mk σ.subst nodeCells))
    (bits : fr.mask.val = mask) (bound : mask < 2^width)
    (lookup : ∀ i v, copied[bitsBelow mask i]? = some v → frameValue self.s fr i = some v)
    (allows : ∀ δ, (∀ i v, i < node.len.val → fr.mask.val.testBit i → frameValue self.s fr i = some v →
      (G.handles.val v).Allows δ) → (G.handles.env target).Allows δ) :
    (∀ i, (CEnv.mk σ.subst nodeCells).cell i = if mask.testBit i then σ.cell i else none) ∧
      (G.handles.env target).Refines (G.handles.env env) := by
  have targetBound := targetRead.frame_bound raw framed frame
  have cells : ∀ i, (CEnv.mk σ.subst nodeCells).cell i = if mask.testBit i then σ.cell i else none := by
    intro i
    by_cases bit : mask.testBit i = true
    · have lt : i < width := by
        by_contra ge
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega : width ≤ i)))
        simp [hz] at bit
      have targetLt : i < node.len.val := by
        by_contra ge
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le targetBound (Nat.pow_le_pow_right (by omega) (by omega : node.len.val ≤ i)))
        simp only [bits] at hz
        simp [hz] at bit
      obtain ⟨v, a, hv, ha, hr⟩ := copied_mask_cell source copy lt bit
      obtain ⟨nd, hn, eq⟩ := Option.map_eq_some_iff.mp raw
      cases eq
      obtain ⟨b, hb, hbr⟩ := (EnvCell.frame hn framed frame targetLt (bits.symm ▸ bit) (lookup i v hv)).read targetRead
      cases hr.functional hbr
      simp [bit, ha, hb]
    · simpa [bit] using targetRead.frame_absent raw framed frame (by simpa [bits] using bit)
  refine ⟨cells, fun δ hδ => allows δ (fun i v lt bit hv => ?_)⟩
  have ltWidth : i < width := by
    by_contra ge
    have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega : width ≤ i)))
    simp [bits, hz] at bit
  obtain ⟨w, a, hw, ha, hr⟩ := copied_mask_cell source copy ltWidth (bits ▸ bit)
  cases hv.symm.trans (lookup i w hw)
  obtain ⟨j, _, _, _, hc⟩ := copied_mask_value copy (List.mem_of_getElem? hw)
  exact hc.origin h.handles δ hδ

end Kernel.Proof.Nbe
