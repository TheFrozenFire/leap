import Lean

open Lean Meta Simp

/-! A simproc that one `simp` run calls several times runs each time in the run's metavariable context as it is then:
the metavariables its earlier calls made are there, and new ones take the next names. A simproc that discharges
through the run's methods has simprocs called again inside its own call. -/

set_option linter.unusedSimpArgs false

def wrap (n : Nat) : Nat := n

dsimproc_decl showWrap (wrap _) := fun e => do
  let_expr wrap n ← e | return .continue
  let m ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"{e}: {m}"
  return .done n

/--
info: wrap 1: ?m.31
---
info: wrap 2: ?m.32
---
info: wrap 3: ?m.33
-/
#guard_msgs in
example : wrap 1 + wrap 2 + wrap 3 = 1 + 2 + 3 := by
  simp only [showWrap]

simproc_decl dischargeWrap (wrap (wrap _)) := fun e => do
  let_expr wrap inner ← e | return .continue
  let goal ← mkEq inner (inner.getArg! 0)
  let r ← (← getMethods).discharge? goal
  logInfo m!"discharged {goal}: {r.isSome}"
  return .continue

/--
info: wrap 4: ?m.7
---
info: discharged wrap 4 = 4: true
---
info: wrap 4: ?m.8
-/
#guard_msgs in
example : wrap (wrap 4) = 4 := by
  simp only [↓dischargeWrap, showWrap]
