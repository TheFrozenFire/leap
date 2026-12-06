module

public import LeapRefinement.Host.ResourceReplay

/-! Typed runtime snapshots and per-activation bind histories at a public boundary. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- An activation retains its entry operands. The instruction ticket is distinct
from the public or worker activation to which its return is projected. -/
inductive Entry (A : ABI) where
  | abi (call : A.Call) (args : A.Args call)
  | site (k : Generated.Site) (arg : Generated.Arg k)
  | work (capture : WorkerClosure)

def Entry.Return {A} : Entry A → Type
  | .abi c args => (ret : A.Return c) × A.Writeback c args ret
  | .site k _ => Generated.Reply k
  | .work _ => WorkerValue × Bool

/-- Per-entry code is fixed by the extraction and the ABI specialization. An
observed ABI return is packed with its writeback into the generated result. -/
structure EntryCode {A : ABI} (e : Entry A) where
  Output : Type
  body : Body Output
  pack : e.Return → Output

abbrev CodeTable (A : ABI) := (e : Entry A) → EntryCode e

structure Saved {A : ABI} (code : CodeTable A) (p : Nat) where
  activation : Activation p
  parent : Option (Activation p)
  entry : Entry A
  frame : CursorState (code entry).body.Frame

structure Resources {A : ABI} (code : CodeTable A) (p : Nat) where
  «public» : A.State
  cells : CellState p
  /-- The most recent live activation is first on its lane. -/
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

structure Runtime {A : ABI} (code : CodeTable A) (p : Nat) where
  base : Resources code p
  now : Resources code p
  log : List (Label A p)
  atom : AtomicExecution p

/-- A completed body's raw return is checked at the actual entry, on the full
instruction projection for its lane and ticket. -/
def FinishedAt {A p} (code : CodeTable A) (owner : Activation p) (e : Entry A)
    (r : e.Return) (inner : List (Label A p)) : Prop :=
  (code e).body.finished (bindEvents owner inner) ((code e).pack r)

def SuspendedAt {A p} {code : CodeTable A} (saved : Saved code p) (inner : List (Label A p)) : Prop :=
  BodyPrefix (code saved.entry).body (.running (code saved.entry).body.entry)
    (bindEvents saved.activation inner) saved.frame

theorem FinishedAt.eval {A p} {code : CodeTable A} {owner : Activation p}
    {e : Entry A} {r : e.Return} {inner : List (Label A p)}
    (h : FinishedAt code owner e r inner) (suffix : Cursor Generated.signature) :
    (code e).body.eval (code e).body.entry (cursorFor owner inner ++ suffix) =
      .ok ((code e).pack r, suffix) := by
  rw [← bindEvents_replies]
  exact Body.finished_eval h suffix

end Leap.Host.Occurrence
