import Layered.Session.ReachStep
import LeapRefinement.Session.Queries
import LeapRefinement.Session.Declare
import Layered.Session.Core
import Layered.Check.PoolReaders

/-!
# Calls that return their input

An inspection returns its input unchanged, and taking the large-checking release flag updates only that flag, which
nothing a reachable input carries reads. Both keep `SessionReach`: the skeleton's invariant by the call's own frame,
and the input's `InputReach` by extending the prefix.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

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

section Release

open Layered.Check

variable {inp : parse.Input} {b : Bool}

theorem InputReady.release {fullInd : Bool} {ij : InputJournal} {d : ReachData} (h : InputReady fullInd ij inp d) :
    InputReady fullInd ij { inp with large_checking_release := b } d where
  cut := { wf := h.cut.wf, closed := h.cut.closed, cells := h.cut.cells }
  live := h.live
  phys := h.phys
  literals := { cached := h.literals.cached, memo := h.literals.memo }
  defer := h.defer
  cached := h.cached
  slots := h.slots
  jobOf := fun s hs => { h.jobOf s hs with }
  joined := h.joined
  waiting := h.waiting
  batch := by
    have hb := h.batch
    revert hb
    cases d.batch with
    | none => exact id
    | some g => exact fun hb => { hb with }
  gens := h.gens
  gensCached := h.gensCached
  quot := h.quot
  block := h.block
  pool := fun s hs => (h.pool s hs).reframe rfl rfl rfl rfl id rfl rfl
  checks := h.checks
  baseHolder := h.baseHolder

theorem InputReach.release {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {d : ReachData}
    (h : InputReach fullInd p ij inp d) : InputReach fullInd p ij { inp with large_checking_release := b } d where
  core := h.core.congr rfl rfl rfl rfl rfl
  finish := by
    rcases h.finish with hf | ⟨H₀, Q₀, mid₀, g, hg⟩
    · exact .inl hf
    · exact .inr ⟨H₀, Q₀, mid₀, g, { hg with }⟩
  frames := h.frames
  frame := h.frame
  transaction := h.transaction
  parents := h.parents
  journaled := h.journaled
  chain := h.chain
  depUndo := h.depUndo
  ready := fun hok => (h.ready hok).release
  failed := h.failed

theorem SessionReach.takeRelease {fullInd : Bool} {p : RustPrefix} {iid : InputId}
    {pre post : HostState} {ret : Bool} {obs : HostObs (.takeRelease iid)}
    (hR : SessionReach fullInd p) (hstep : StepGraph (endState p) ⟨.takeRelease iid, pre, ret, post, obs⟩) :
    SessionReach fullInd (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩]) := by
  obtain ⟨hF, inp, inp', hpre, hcall, hU⟩ := hstep
  have hinp' : inp' = { inp with large_checking_release := inp'.large_checking_release } := by
    unfold parse.Input.take_large_checking_release at hcall
    obtain ⟨⟨r, b1⟩, -, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rfl
  obtain ⟨hHpre, hCpre⟩ := hR.inv.frame hF
  obtain ⟨ij, hij, hijid, hc⟩ := hCpre.entry hpre
  have hpost : post.inputs iid = some inp' := by rw [hU.1]; simp
  have hf : inp'.transaction_failed = inp.transaction_failed := by rw [hinp']
  have hsame : MapSame inp inp' := fun k => by rw [hinp']
  have hadv := advance_eq (journal p) ⟨.takeRelease iid, pre, ret, post, obs⟩
  rw [journal_nextEvent] at hadv
  simp only [advanceAt, hij, hpost] at hadv
  have hRpre := ReachAll.frame (fullInd := fullInd) hR.input hF
  obtain ⟨d, hd⟩ := hRpre iid ij inp hij hpre
  refine ⟨SessionInv.of_step (hHpre.frameUpdate (by simp [hpre]) hU)
    (by rw [hadv]; exact hCpre.frameUpdate hU hijid (hc.keep _ hf hsame)), ?_⟩
  have hd' : InputReach fullInd (p ++ [⟨.takeRelease iid, pre, ret, post, obs⟩])
      { ij with failed := inp'.transaction_failed, arenas := captureArenas inp' } inp' d := by
    have reach := ((hd.release (b := inp'.large_checking_release)).append
      [⟨.takeRelease iid, pre, ret, post, obs⟩]).setJournal inp'.transaction_failed (captureArenas inp')
    rw [← hinp'] at reach
    exact reach
  have hall := ReachAll.frameUpdate hRpre hU hd'
  intro j ij' inp'' hj hinp''
  rw [journal_snoc, hadv] at hj
  rw [endState_snoc] at hinp''
  exact hall j ij' inp'' hj hinp''

end Release

end Layered.Session
