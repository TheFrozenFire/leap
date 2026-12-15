import Lean.Elab.Tactic.Basic
import Lean.Elab.Command

open Lean Meta Elab Tactic

-- Leave reduction of the theorem's type to the kernel.
elab "proveZero" : tactic => do
  let proof ← mkEqRefl (mkNatLit 0)
  (← getMainGoal).assign proof
  replaceMainGoal []

def countDown : Nat → Nat
  | 0 => 0
  | n+1 => countDown n

set_option maxHeartbeats 100 in
theorem bounded : countDown 30000 = 0 := by proveZero

theorem restored : countDown 30000 = 0 := by proveZero

-- A tactic's addDecl reads its local options. The proof's command publishes
-- the staged declarations after withOptions has returned.
elab "stageZero " n:num mode:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let ty ← mkEq (mkApp (mkConst ``countDown) (mkNatLit 30000)) (mkNatLit 0)
  let proof ← mkEqRefl (mkNatLit 0)
  let name := parent ++ `staged
  withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o n.getNat) 811) (mode.getId == `deferred)) do
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := proof })
  if n.getNat == 0 then
    withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o 31789) 812) false) do
      addDecl (.thmDecl { name := parent ++ `dependent, levelParams := [], type := ty, value := mkConst name })
    addDecl (.thmDecl { name := parent ++ `sibling, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  (← getMainGoal).assign (mkConst ``True.intro)
  replaceMainGoal []

theorem lowSync : True := by stageZero 100 immediate
theorem lowAsync : True := by stageZero 100 deferred
theorem unlimited : True := by stageZero 0 deferred

set_option maxHeartbeats 100 in
theorem unlimitedInLowScope : True := by stageZero 0 deferred

-- A command catches a refusal. Checking the replacement at the declared type
-- requires the same conversion as checking the declaration itself.
run_meta do
  let eq ← mkEq (mkApp (mkConst ``countDown) (mkNatLit 30000)) (mkNatLit 0)
  let heavy := mkApp (mkLambda `h .default eq (mkConst ``False)) (← mkEqRefl (mkNatLit 0))
  for (name, n) in [(`recoverLocal, 31415), (`recoverZero, 0), (`recoverLow, 100)] do
    let mut caught := false
    try
      withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o n) 811) false) do
        addDecl (.thmDecl { name, levelParams := [], type := heavy, value := mkConst ``True.intro })
    catch _ => caught := true
    unless caught do throwError "expected refusal"
    let _ ← getConstInfo name
    let use := mkApp (mkLambda `x .default heavy (mkConst ``True.intro)) (mkConst name)
    let accepted := (Kernel.check (← getEnv) {} use).isOk
    unless accepted == (n != 100) do throwError "wrong fallback for {name}"
