import Layered.Session.ReachStep
import LeapRefinement.Session.Queries
import LeapRefinement.Session.Declare

/-!
# Calls that return their input

An inspection returns its input unchanged, so it keeps `SessionReach`: the skeleton's invariant by the call's own
frame, and the input's `InputReach` by extending the prefix.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement

namespace Layered.Session

theorem SessionReach.inspect {fullInd : Bool} {p : RustPrefix} {iid : InputId} {op : InspectOp}
    {pre post : HostState} {ret : op.Ret} {obs : HostObs (.inspect iid op)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.inspect iid op, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.inspect iid op, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, hpre, -, hU⟩ := hstep
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp := by rw [hU.1]; simp
  have hadv := advance_eq (journal p) ⟨.inspect iid op, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ rfl (MapSame.refl _))), ?_⟩
  have hall := ReachAll.frameUpdate hRpre hU
    ((hd.append [⟨.inspect iid op, pre, ret, post, obs⟩]).setJournal inp.transaction_failed (captureArenas inp))
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Layered.Session
