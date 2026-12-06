import Layered.Session.Reach
import LeapRefinement.Session.Step

/-!
# Generic steps of the reachable-prefix invariant

`SessionReach` holds at the empty prefix. Its per-input part survives extending the prefix, the caller's drops before a
call, and an update of one input whose new journal entry and value carry their own `InputReach`.
-/

set_option autoImplicit false

open Leap.EndStatement

namespace Layered.Session

/-- Every live input of a host state that has a journal entry carries `InputReach` at a prefix. -/
def ReachAll (fullInd : Bool) (p : RustPrefix) (st : HostState) (s : Journal) : Prop :=
  ∀ iid ij inp, s.inputs iid = some ij → st.inputs iid = some inp → ∃ d, InputReach fullInd p ij inp d

theorem FrameReach.append {p : RustPrefix} (q : RustPrefix) {iid : InputId} {below : Nat} {s : SavedFrame}
    (h : FrameReach p iid below s) : FrameReach (p ++ q) iid below s :=
  { h with
    event := by
      obtain ⟨spre, spost, sobs, he, hi, ht⟩ := h.event
      exact ⟨spre, spost, sobs, getElem?_snoc_of_some he, hi, ht⟩ }

theorem InputReach.append {fullInd : Bool} {p : RustPrefix} (q : RustPrefix) {ij : InputJournal}
    {inp : Kernel.parse.Input} {d : ReachData} (h : InputReach fullInd p ij inp d) :
    InputReach fullInd (p ++ q) ij inp d :=
  { h with frame := fun i s hs => (h.frame i s hs).append q }

/-- A journal entry's recorded poison flag and arenas are not read by `InputReach`. -/
theorem InputReach.setJournal {fullInd : Bool} {p : RustPrefix} {ij : InputJournal} {inp : Kernel.parse.Input}
    {d : ReachData} (h : InputReach fullInd p ij inp d) (f : Bool) (a : CapturedArenas) :
    InputReach fullInd p { ij with failed := f, arenas := a } inp d :=
  { h with ready := fun hok => { h.ready hok with } }

theorem ReachAll.append {fullInd : Bool} {p : RustPrefix} (q : RustPrefix) {st : HostState} {s : Journal}
    (h : ReachAll fullInd p st s) : ReachAll fullInd (p ++ q) st s := fun iid ij inp hij hinp =>
  let ⟨d, hd⟩ := h iid ij inp hij hinp
  ⟨d, hd.append q⟩

theorem SessionReach.nil (fullInd : Bool) : SessionReach fullInd ([] : RustPrefix) where
  inv := SessionInv.nil
  input := fun _ _ _ h => by simp [journal_nil, Journal.empty] at h

/-- The per-input part survives the caller's drops before a call. -/
theorem ReachAll.frame {fullInd : Bool} {p : RustPrefix} {c : Call} {obs : HostObs c} {pre : HostState}
    (h : ReachAll fullInd p (endState p) (journal p)) (hF : HostFrameBetween (endState p) obs pre) :
    ReachAll fullInd p pre (erasedJournal (journal p) obs.droppedInputs) := by
  intro iid ij inp hij hinp
  rw [erasedJournal_inputs] at hij
  rw [hF.1] at hinp
  split at hij
  · simp at hij
  · rename_i hd
    rw [ite_eq_right hd] at hinp
    exact h iid ij inp hij hinp

/-- Updating one input's journal entry and value keeps the per-input part when the new pair carries its own. -/
theorem ReachAll.update {fullInd : Bool} {p q : RustPrefix} {pre post : HostState} {s : Journal} {iid : InputId}
    {ij' : InputJournal} {inp' : Kernel.parse.Input} {d' : ReachData} (h : ReachAll fullInd p pre s)
    (hin : ∀ j, post.inputs j = if j = iid then some inp' else pre.inputs j)
    (hr : InputReach fullInd (p ++ q) ij' inp' d') :
    ReachAll fullInd (p ++ q) post (s.setInput iid ij') := by
  intro j ij inp hj hinp
  simp only [Journal.setInput] at hj
  rw [hin] at hinp
  split at hj
  · rename_i hji
    rw [ite_eq_left hji] at hinp
    simp only [Option.some.injEq] at hj hinp
    subst hj hinp
    exact ⟨d', hr⟩
  · rename_i hji
    rw [ite_eq_right hji] at hinp
    exact (h j ij inp hj hinp).elim fun d hd => ⟨d, hd.append q⟩

theorem ReachAll.frameUpdate {fullInd : Bool} {p q : RustPrefix} {pre post : HostState} {s : Journal}
    {iid : InputId} {ij' : InputJournal} {inp' : Kernel.parse.Input} {d' : ReachData} (h : ReachAll fullInd p pre s)
    (hU : FrameUpdateInput pre post iid inp') (hr : InputReach fullInd (p ++ q) ij' inp' d') :
    ReachAll fullInd (p ++ q) post (s.setInput iid ij') :=
  h.update hU.1 hr

end Layered.Session
