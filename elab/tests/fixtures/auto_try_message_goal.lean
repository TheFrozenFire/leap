import Lean.Elab.Tactic.Try
open Lean Meta Elab Tactic

opaque P : Prop
axiom Pintro : P

@[try_suggestion]
def autoTryTestSuggestion (goal : MVarId) (_info : Try.Info) :
    MetaM (Array (TSyntax `tactic)) := goal.withContext do
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  if ty.isConstOf ``P then
    return #[← `(tactic| exact $(mkIdent ``Pintro))]
  return #[]

set_option debug.tactic.try.onlyUserSuggestions true
set_option autoTry.onEmptyProof true

/--
error: unsolved goals
⊢ P
---
info: Try this:
  [apply] exact Pintro
-/
#guard_msgs in
example : P := by
