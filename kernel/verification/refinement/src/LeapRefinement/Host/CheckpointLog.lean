module

public import LeapRefinement.Host.Checkpoint
public import LeapRefinement.Host.Generated

/-! The projection of the process log onto checkpoint instructions. A linearization can
survive at the end of a prefix before its instruction has returned. -/

@[expose] public section

open Aeneas.Std Kernel

namespace Leap.Host

abbrev DrawSite := Generated.Site.draw_parse_transaction_Input_checkpoint

structure DrawCall (p : Nat) where
  lane : ResourceId p .lane
  parent : ResourceId p .invocation
  ticket : ResourceId p .invocation
  arg : Generated.Arg DrawSite

structure DrawRecord (p : Nat) where
  call : DrawCall p
  answer : Option UInt64

def DrawRecord.reply {p} (r : DrawRecord p) : ReplyAt Generated.signature :=
  ⟨DrawSite, r.call.arg, r.answer.map (fun v => ⟨v.toBitVec⟩), r.call.ticket.serial⟩

inductive DrawEvent (p : Nat) where
  | linearize (record : DrawRecord p)
  | returned (record : DrawRecord p)

structure DrawState (p : Nat) where
  counter : UInt64
  /-- Entries persist after return, so an instruction ticket cannot be used twice. -/
  issued : ResourceId p .invocation → Option (DrawRecord p × Bool)

def DrawState.initial (p : Nat) : DrawState p := ⟨0, fun _ => none⟩

def DrawState.mark {p} (s : DrawState p) (r : DrawRecord p) (returned : Bool) :=
  fun id => if id = r.call.ticket then some (r, returned) else s.issued id

inductive DrawStep {p} : DrawState p → DrawEvent p → DrawState p → Prop where
  | linearize {s r next} (counterArg : parse.transaction.CHECKPOINTS = .ok r.call.arg)
      (fresh : s.issued r.call.ticket = none)
      (update : drawCheckpoint s.counter = (r.answer, next)) :
      DrawStep s (.linearize r) ⟨next, s.mark r false⟩
  | returned {s r} (pending : s.issued r.call.ticket = some (r, false)) :
      DrawStep s (.returned r) { s with issued := s.mark r true }

/-- An ordinary process event has no draw transition. Its position still counts. -/
inductive DrawReplay {p} : DrawState p → List (Option (DrawEvent p)) → DrawState p → Prop where
  | nil (s) : DrawReplay s [] s
  | skip {s xs t} : DrawReplay s xs t → DrawReplay s (none :: xs) t
  | cons {s e mid xs t} : DrawStep s e mid → DrawReplay mid xs t →
      DrawReplay s (some e :: xs) t

def drawProjection {p} (start : Nat) : List (Option (DrawEvent p)) → List CheckpointDraw
  | [] => []
  | some (.linearize r) :: xs => ⟨start, r.answer⟩ :: drawProjection (start + 1) xs
  | _ :: xs => drawProjection (start + 1) xs

theorem DrawReplay.checkpointDraws {p} {s t : DrawState p} {xs}
    (h : DrawReplay s xs t) (start : Nat) :
    CheckpointDraws s.counter (drawProjection start xs) t.counter := by
  induction h generalizing start with
  | nil => exact .nil _
  | skip _ ih => exact ih (start + 1)
  | cons step _ ih =>
    cases step with
    | linearize _ _ update => exact .cons update (ih (start + 1))
    | returned _ => exact ih (start + 1)

end Leap.Host
