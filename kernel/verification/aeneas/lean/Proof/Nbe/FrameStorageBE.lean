import Proof.Nbe.Use

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

/-- Every framed environment references an occupied frame and every mask-selected captured slot is occupied. -/
def FrameStorage (R : Rd) : Prop :=
  ∀ (e : nbe.EnvId) node, R.s.envs.val[e.val]? = some node → node.frame ≠ nbe.NONE →
    ∃ fr, R.s.frames.val[node.frame.val]? = some fr ∧
      ∀ i, fr.mask.val.testBit i = true → (frameValue R.s fr i).isSome

/-- Frame completeness makes every selected lookup stable under scratch-vector growth. -/
theorem FrameStorage.frameValue_back {R : Rd} (h : FrameStorage R) {e : nbe.EnvId} {node : nbe.EnvNode} {fr : nbe.Frame} {i : Nat} {v : nbe.V}
    (hn : R.s.envs.val[e.val]? = some node) (hf : node.frame ≠ nbe.NONE)
    (hfr : R.s.frames.val[node.frame.val]? = some fr) (hm : fr.mask.val.testBit i = true)
    {values : alloc.vec.Vec nbe.V}
    (hx : ∀ (j : Nat) x, R.s.frame_values.val[j]? = some x → values.val[j]? = some x)
    (hv : frameValue {R.s with frame_values := values} fr i = some v) :
    frameValue R.s fr i = some v := by
  obtain ⟨fr', hfr', occupied⟩ := h e node hn hf
  cases hfr.symm.trans hfr'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (occupied i hm)
  have hnew := hx _ _ hw
  change frameValue {R.s with frame_values := values} fr i = some w at hnew
  rw [hv] at hnew
  cases hnew
  exact hw

/-- Complete frame storage preserves all handle origins when temporary copied values are appended. -/
theorem HandlesOK.frameValues {W H R} (h : HandlesOK W H R) (complete : FrameStorage R)
    (values : alloc.vec.Vec nbe.V)
    (hx : ∀ (j : Nat) x, R.s.frame_values.val[j]? = some x → values.val[j]? = some x) :
    HandlesOK W H ⟨R.names, {R.s with frame_values := values}, R.environment⟩ := by
  refine ⟨h.slots, ?_, h.spines, h.root, h.empty, h.localHeads, h.unused, h.substRoots⟩
  intro e node hn
  refine ⟨(h.envs e node hn).1, ?_⟩
  intro hf fr hfr i v hm hv
  exact (h.envs e node hn).2 hf fr hfr i v hm
    (complete.frameValue_back hn hf hfr hm hx hv)

/-- Every selected frame slot remains occupied when scratch storage grows. -/
theorem FrameStorage.frameValues {R : Rd} (h : FrameStorage R) (values : alloc.vec.Vec nbe.V)
    (hx : ∀ (j : Nat) x, R.s.frame_values.val[j]? = some x → values.val[j]? = some x) :
    FrameStorage ⟨R.names, {R.s with frame_values := values}, R.environment⟩ := by
  intro e node hn hf
  obtain ⟨fr, hfr, occupied⟩ := h e node hn hf
  refine ⟨fr, hfr, ?_⟩
  intro i hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (occupied i hi)
  exact Option.isSome_iff_exists.mpr ⟨v, hx _ _ hv⟩

end Kernel.Proof.Nbe
