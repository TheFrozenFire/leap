import Lean
open Lean Meta

universe u

-- A metavariable Lean code assigns, instantiated in a level Lean code made: the changed `max` is rebuilt as the C++
-- `mk_max` of `instantiateMVars` builds it, which keeps `max 1 (u+1)` (`mkLevelMax'` would give `u+1`).
/--
info: max 1 (u + 1)
---
info: max 1 (u + 1)
-/
#guard_msgs in
run_meta do
  let v ← mkFreshLevelMVar
  let l := mkLevelMax Level.one v
  assignLevelMVar v.mvarId! (mkLevelSucc (mkLevelParam `u))
  logInfo m!"{(← instantiateMVars (mkSort l)).sortLevel!}"
  logInfo m!"{← instantiateLevelMVars l}"
