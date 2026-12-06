module

public import LeapRefinement.Host.BodyComposition

/-! The checkpoint caller's typed program. After a successful flush it reads the
process static, consumes the draw at that bind, and executes the generated tail on
the actual returned receiver. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Kernel
open Leap.Host.Generated

structure Compiled {α : Type} (core : Core signature α) where
  body : Body α
  correct : body.MatchesCore core

noncomputable def Compiled.lift {α : Type} (v : Result α) : Compiled (liftCore v) :=
  ⟨Body.lift v, Body.MatchesCore.lift v⟩

noncomputable def Compiled.read (site : Site) (arg : Arg site) : Compiled (takeReply site arg) :=
  ⟨Body.read site arg, Body.MatchesCore.read site arg⟩

def Compiled.bind {α β} {f : Core signature α} {g : α → Core signature β}
    (first : Compiled f) (next : ∀ a, Compiled (g a)) : Compiled (bindCore f g) :=
  ⟨first.body.bind (fun a => (next a).body), first.correct.bind (fun a => (next a).correct)⟩

noncomputable def checkpointProgram
    (flush : ∀ inp, Compiled (flushCore inp).core) (inp : parse.Input) :
    Compiled (checkpointCore inp).core := by
  apply Compiled.bind (flush inp)
  intro (r, settled)
  cases r with
  | Err err => exact Compiled.lift (.ok (core.result.Result.Err err, settled))
  | Ok _ =>
    apply Compiled.bind (Compiled.lift parse.transaction.CHECKPOINTS)
    intro counter
    apply Compiled.bind (Compiled.read .draw_parse_transaction_Input_checkpoint counter)
    intro owner
    exact Compiled.lift (parse.transaction.Input.checkpoint_after_flush settled owner)

end Leap.Host.Occurrence
