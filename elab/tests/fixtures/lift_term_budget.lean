import Lean
open Lean

set_option maxHeartbeats 20000 in
run_cmd do
  let before ← IO.getNumHeartbeats
  IO.addHeartbeats 20000001
  Elab.Command.liftTermElabM do
    for i in [:512] do
      let e := mkApp2 (mkConst ``Nat.add) (mkNatLit i) (mkNatLit 1)
      unless (← Meta.whnf e).rawNatLit? == some (i + 1) do
        throwError "expected a reduced numeral"
  unless (← IO.getNumHeartbeats) > before + 20000000 do
    throwError "the lift lost work"
