module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `grind`'s own simprocs are Lean's builtin simproc declarations (`builtin_simproc_decl`), which `recordSimpUses`
does not record: the module's dependencies are the tactics' modules alone. -/

theorem grindProbe (a b : Nat) (h : a = b) : b = a := by grind

/--
info: Init.Grind.Tactics false false
Init.Notation false false
Init.Tactics false false
-/
#guard_msgs in
open Lean in
#eval show CoreM Unit from do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e
