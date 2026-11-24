module
public meta import Lean.Elab.Command
public section

open Lean Elab Command

/-! `#eval` of a command action that elaborates the commands it generates (Aeneas's `generateReadDiscriminant`):
the commands run in the environment `#eval` restored, which has no `_eval`, and each `#eval` adds its own. -/

meta def evalCodeCmds (n : Name) : CommandElabM Unit := do
  let f := mkIdent (`evalCode ++ n)
  let inst := mkIdent (`instEvalCode ++ n)
  let ty := mkIdent n
  let cmds : List Syntax ← liftTermElabM do
    let defStx ← `(@[expose] public def $f:ident (x : $ty) : Nat := match x with | _ => 7)
    let instStx ← `(@[expose] public instance $inst:ident : Inhabited (Option $ty) where default := none)
    pure [defStx.raw, instStx.raw]
  cmds.forM elabCommand

#eval evalCodeCmds ``Bool
#eval evalCodeCmds ``Ordering

example : evalCode.Bool true = 7 := rfl
example : evalCode.Ordering .lt = 7 := rfl

run_cmd do
  if (← getEnv).contains (mkPrivateName (← getEnv) `_eval) then throwError "`_eval` outlived its `#eval`"

/-! Lean code that elaborates `#eval` commands in a loop: each adds its own `_eval`, in the environment the one before
restored. -/

run_cmd do
  for i in [0:4] do
    elabCommand (← `(#eval $(Lean.quote i) + 1))
