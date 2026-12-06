module

public import LeapRefinement.EndStatement.ModuleJournal

/-!
# The module journal on session calls

On a prefix of session calls only, the module journal's observations outside the module-only kinds are M1's
observations of the projected prefix, each as `ofSession`.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel

/-- A frame on an input's stack after M1's `advance` was on its stack before, or is the frame a successful
`checkpoint` of that input pushed, with the returned token. -/
theorem advance_frames {s : Journal} {ev : CallEvent} {i : InputId} {ij' : InputJournal} {fr : FrameState}
    (h : (advance s ev).1.inputs i = some ij') (hfr : fr ∈ ij'.frames) :
    (∃ ij, s.inputs i = some ij ∧ fr ∈ ij.frames) ∨
      (match ev with
        | ⟨.checkpoint j, _, .Ok tid, post, _⟩ => j = i ∧ fr.tokenId = tid ∧ (post.inputs i).isSome
        | _ => False) := by
  rcases ev with ⟨call, pre, ret, post, obs⟩
  unfold advance advanceAt at h
  cases call <;> simp only at h <;> (repeat' split at h) <;>
    simp_all [Journal.setInput, eraseDropped] <;> (repeat' split at h) <;> simp_all [Journal.setInput, eraseDropped]
  all_goals (try subst h)
  all_goals (try simp_all)
  all_goals (rcases hfr with rfl | hfr <;> simp_all)


end Leap.EndStatement
