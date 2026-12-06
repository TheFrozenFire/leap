module

public import LeapRefinement.Host.CheckpointLog
public import LeapRefinement.Host.WorkerEvents
public import LeapRefinement.Host.ThreadEvents

/-! Typed entry, return, instruction and resource observations in a chronological process log. -/

@[expose] public section

namespace Leap.Host.Occurrence

universe u

/-- The public alphabet supplies the Rust argument and result types at each entry. -/
structure ABI where
  State : Type
  Call : Type u
  Args : Call → Type
  Return : Call → Type
  Writeback : (c : Call) → Args c → Return c → Type

/-- The lane and the activation whose body directly consumes the instruction reply. -/
structure Activation (p : Nat) where
  lane : ResourceId p .lane
  ticket : ResourceId p .invocation
  deriving DecidableEq

inductive Observation (A : ABI) (p : Nat) where
  | enterABI (call : A.Call) (args : A.Args call)
  | leaveABI (call : A.Call) (args : A.Args call) (ret : A.Return call)
      (outputs : A.Writeback call args ret)
  | beginSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | returnSite (reply : ReplyAt Generated.signature)
  | draw (ticket : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64)
  | worker (op : WorkerOp p) (answer : op.Reply)
  | pushScope (heartbeats : Aeneas.Std.U64) (depth : Aeneas.Std.U32)
      (flag : ResourceId p .flag) (guardId : ResourceId p .scope)
  | popScope (guardId : ResourceId p .scope)
  | bindPool (pool : ResourceId p .pool)
  | flagWrite (flag : ResourceId p .flag) (value : Bool)
  | poll (flag : Flag p) (source : WriteId) (value : Bool)

/-- Position is the index in the process-wide list. Atomics share this coordinate space. -/
structure Label (A : ABI) (p : Nat) where
  activation : Activation p
  observation : Observation A p

def cursorFor {A p} (owner : Activation p) (ls : List (Label A p)) : Cursor Generated.signature :=
  ls.filterMap fun l => match l.observation with
    | .returnSite r => if l.activation = owner then some r else none
    | _ => none

def Label.isABI {A p} (l : Label A p) : Bool :=
  match l.observation with
  | .enterABI .. | .leaveABI .. => true
  | _ => false

def BetweenOnly {A p} (ls : List (Label A p)) : Prop :=
  ∀ l ∈ ls, l.isABI = false

def InsideABI {A p} (lane : ResourceId p .lane) (ls : List (Label A p)) : Prop :=
  ∀ l ∈ ls, l.activation.lane = lane → l.isABI = false

/-- Both the instruction return and its earlier linearization denote the same Rust-width answer. -/
def Label.drawEvent {A p} (l : Label A p) : Option (DrawEvent p) :=
  match l.observation with
  | .draw ticket arg answer =>
    some (.linearize ⟨⟨l.activation.lane, l.activation.ticket, ticket, arg⟩, answer⟩)
  | .returnSite ⟨.draw_parse_transaction_Input_checkpoint, arg, answer, ticket⟩ =>
    some (.returned ⟨⟨l.activation.lane, l.activation.ticket, ⟨ticket⟩, arg⟩,
      answer.map (fun x => ⟨x.bv⟩)⟩)
  | _ => none

end Leap.Host.Occurrence
