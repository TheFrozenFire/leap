import Layered.Stateful.Inductive
import LeapRefinement.Host.Accessors

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement

namespace Layered.Stateful

/-- The actual reply consumed by the declaration-save run gives the same
saved token and environment in the reply model. -/
theorem save_decls_reply_of_twin {ev ev' : env.Environment} {saved : env.SavedDecls}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt (Twin.Body.Kernel.env.Environment.save_decls ev) q = .ok (saved, ev')) :
    ∃ reply, ArcReplyOK ev.decls reply ∧ saveDeclsReply ev reply = .ok (saved, ev') := by
  obtain ⟨_, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.env.Environment.save_decls.eq_body] at run
  obtain ⟨reply, _, read, tail⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  refine ⟨reply, ?_, (body_lift_ok tail).1⟩
  obtain ⟨_, _, h⟩ := legal ⟨.arcGetMut .declMap, ev.decls, reply, ticket⟩
    (by rw [cursor]; exact List.mem_cons_self ..)
  cases h with
  | arcGetMut hSome hNone => exact ⟨hSome, hNone⟩

end Layered.Stateful
