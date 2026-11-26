module

public import Mathlib.Tactic.Attr.Register
public import Mathlib.Tactic.Attr.Core
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A simp set argument records the module declaring its extension (`getSimpExtension?`), and a theorem `simp` uses
records the module that gave it the set's attribute (`indirectModUseExt`): `functor_norm` is registered in
`Mathlib.Tactic.Attr.Register` and given to `pure_bind` in `Mathlib.Tactic.Attr.Core`. -/

theorem simpSetProbe (x : Nat) (f : Nat → Option Nat) : (pure x >>= f) = f x := by
  simp only [functor_norm]

/--
info: Init.Control.Lawful.Basic false false
Init.Notation false false
Init.SimpLemmas false false
Init.Tactics false false
Mathlib.Tactic.Attr.Core false false
Mathlib.Tactic.Attr.Register false false
-/
#guard_msgs in
open Lean in
#eval show CoreM Unit from do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e
