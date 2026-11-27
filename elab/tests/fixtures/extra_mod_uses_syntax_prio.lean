module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `syntax` evaluates its priority in the command's exporting view: the macro `default + 1` expands with
(`Init.Meta`'s `addPrio`) is an exported dependency of a global syntax. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

syntax (name := prioProbe) (priority := default + 1) "prio_probe" : term

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Meta true false
Init.Notation false false
Init.Notation true false
-/
#guard_msgs in
#eval dumpExtraModUses
