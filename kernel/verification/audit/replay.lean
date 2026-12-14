import LeanChecker

/-!
# Replay one module with stock `leanchecker`

Replays the declarations of the module named by `REPLAY_MODULE` with stock `replayFromImports`, the function the
`leanchecker` command runs for each module it selects, from this toolchain's `LeanChecker.olean`. The module name is
exact, not a prefix. Run as `REPLAY_MODULE=M lake env lean ../audit/replay.lean` from the refinement root. It prints
the `LeanChecker.olean` it loaded, then `replayed M` once the replay has returned; any failure is an error.
-/

open Lean

unsafe def replayRequested : IO Unit := do
  let some name ← IO.getEnv "REPLAY_MODULE" | throw <| IO.userError "REPLAY_MODULE is not set"
  let module := name.toName
  if module.isAnonymous then
    throw <| IO.userError s!"not a module name: {name}"
  -- The search path is the one this `lean` process imported `LeanChecker` with; it is not reset.
  let loaded ← IO.FS.realPath (← findOLean `LeanChecker)
  let canonical ← IO.FS.realPath ((← getLibDir (← getBuildDir)) / "LeanChecker.olean")
  unless loaded == canonical do
    throw <| IO.userError s!"LeanChecker.olean resolved to {loaded}, not this toolchain's {canonical}"
  IO.println s!"leanchecker-olean {loaded}"
  replayFromImports module
  IO.println s!"replayed {module}"

#eval replayRequested
