module
public meta import Lean.Elab.Command

open Lean

/-! `#eval`'s `elabTermForEval` reports the metavariables the native term elaborator left unassigned through the
term state's error registry (`Term.logUnassignedUsingErrorInfos`): implicit arguments with their names, and
placeholders. -/

set_option pp.mvars false

/--
-/
#guard_msgs in
#eval none

/--
-/
#guard_msgs in
#eval [].head?

def c {α} : Sum α Nat := Sum.inr 10

def Sum.someRight {α β} (s : Sum α β) : Option β :=
  match s with
  | Sum.inl _ => none
  | Sum.inr b => some b

/--
-/
#guard_msgs in
#eval Sum.someRight c

def foo {n : Nat} := 2 * n

/--
-/
#guard_msgs in
#eval foo

/--
-/
#guard_msgs in
#eval show CoreM Unit from do
  (← getEnv).constants.fold _ _
