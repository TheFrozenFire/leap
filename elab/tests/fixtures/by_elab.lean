import Lean

open Lean Elab Term

example : True := by_elab { return mkConst ``True.intro }

example (n : Nat) : n = n := by_elab fun expectedType? => do
  let some expectedType := expectedType? | throwError "expected a type"
  let (_, lhs, _) ← Meta.matchEq? expectedType | throwError "expected an equality"
  unless lhs.isFVar do throwError "expected the local parameter"
  elabTerm (← `(rfl)) expectedType?

#check by_elab fun expectedType? => do
  unless expectedType?.isNone do throwError "unexpected expected type"
  return mkNatLit 42
