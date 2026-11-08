import Proof.Nbe.Use
import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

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

/-- Initialization leaves only the unframed identity environment. -/
theorem store_init_frameStorage {s s' : nbe.Store} {names environment}
    (he : s.envs.val = []) (call : nbe.Store.init s = ok s') :
    FrameStorage ⟨names, s', environment⟩ := by
  unfold nbe.Store.init at call
  simp only [nbe.Slot.new, bind_ok] at call
  obtain ⟨vals, _, call⟩ := bind_eq_ok call
  obtain ⟨nodes, _, call⟩ := bind_eq_ok call
  obtain ⟨envs, pushed, call⟩ := bind_eq_ok call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have hv := vec_push pushed
  rw [he, List.nil_append] at hv
  intro e node hn hf
  change envs.val[e.val]? = some node at hn
  rw [hv] at hn
  simp only [List.getElem?_singleton] at hn
  split at hn
  · cases Option.some.inj hn
    exact (hf rfl).elim
  · cases hn

/-- Default store construction establishes occupied framed storage. -/
theorem store_default_frameStorage {s : nbe.Store} {names environment}
    (call : nbe.Store.Insts.CoreDefaultDefault.default = ok s) :
    FrameStorage ⟨names, s, environment⟩ := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at call
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new, bind_ok] at call
  repeat' (first | exact store_init_frameStorage rfl call | obtain ⟨_, _, call⟩ := bind_eq_ok call)

/-- Clearing reinstalls occupied framed storage. -/
theorem store_clear_frameStorage {s s' : nbe.Store} {names environment}
    (call : nbe.Store.clear s = ok s') : FrameStorage ⟨names, s', environment⟩ := by
  unfold nbe.Store.clear at call
  simp only [alloc.vec.Vec.clear, bind_ok] at call
  repeat' (first | exact store_init_frameStorage rfl call | obtain ⟨_, _, call⟩ := bind_eq_ok call)

end Kernel.Proof.Nbe
