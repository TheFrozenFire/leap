import Proof.Nbe.PrunedFrameBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- An environment's immutable substitution field denotes its captured assignment. -/
theorem EnvRep.assignment {R : Rd} {env : nbe.EnvId} {σ : CEnv} {node : Rd.EnvCore}
    (source : EnvRep R env σ) (raw : R.envAt env = some node) : R.SubstReads node.subst σ.subst := by
  cases source with
  | root hn hf hl hs => cases raw.symm.trans hn; exact hs
  | cons hn hf hl hs hv hp => cases raw.symm.trans hn; exact hs
  | frame hn hf hfr hb hs hl hnone hpresent hread => cases raw.symm.trans hn; exact hs

/-- Appending capture arrays preserves all old value and environment readings. -/
theorem captureAppend_extends (R : Rd) (envs : alloc.vec.Vec nbe.EnvNode)
    (frames : alloc.vec.Vec nbe.Frame) (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (envHold : ∀ (i : Nat) (x : nbe.EnvNode), R.s.envs.val[i]? = some x → envs.val[i]? = some x)
    (frameHold : ∀ (i : Nat) (x : nbe.Frame), R.s.frames.val[i]? = some x → frames.val[i]? = some x)
    (valueHold : ∀ (i : Nat) (x : nbe.V), R.s.frame_values.val[i]? = some x → values.val[i]? = some x) :
    StoreExtends R (R.captureStore envs frames values ids) := by
  refine ⟨.refl _, .refl _, fun _ _ h => h, ?_, fun _ _ h => h, frameHold, valueHold,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩
  intro e node hn
  obtain ⟨nd, hnd, eq⟩ := Option.map_eq_some_iff.mp hn
  cases eq
  simp [Rd.captureStore, Rd.envAt, envHold _ _ hnd]

/-- Every occupied element of a packed suffix remains at its rank after appending. -/
theorem frameValue_suffix {s : nbe.Store} {values : alloc.vec.Vec nbe.V}
    {copied : List nbe.V} {fr : nbe.Frame} {mask : Nat}
    (appended : values.val = s.frame_values.val ++ copied)
    (start : fr.start.val = s.frame_values.val.length) (bits : fr.mask.val = mask)
    {i v} (hv : copied[bitsBelow mask i]? = some v) :
    frameValue {s with frame_values := values} fr i = some v := by
  simp only [frameValue, start, bits]
  rw [appended, List.getElem?_append_right (by omega)]
  simpa using hv

/-- Complete framed storage persists through append-only capture arrays. -/
theorem FrameStorage.captureAppend {R : Rd} (h : FrameStorage R)
    (envs : alloc.vec.Vec nbe.EnvNode) (frames : alloc.vec.Vec nbe.Frame)
    (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (growth : StoreExtends R (R.captureStore envs frames values ids))
    (back : ∀ (e : nbe.EnvId) (node : nbe.EnvNode), envs.val[e.val]? = some node → node.frame ≠ nbe.NONE →
      (R.s.envs.val[e.val]? = some node) ∨
      ∃ fr, frames.val[node.frame.val]? = some fr ∧
        ∀ i, fr.mask.val.testBit i = true → (frameValue (R.captureStore envs frames values ids).s fr i).isSome) :
    FrameStorage (R.captureStore envs frames values ids) := by
  intro e node hn hf
  rcases back e node hn hf with old | fresh
  · obtain ⟨fr, hfr, occupied⟩ := h e node old hf
    refine ⟨fr, growth.frames _ _ hfr, fun i hi => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (occupied i hi)
    rw [growth.frameValue hv]
    rfl
  · exact fresh

end Kernel.Proof.Nbe
