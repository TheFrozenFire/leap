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
