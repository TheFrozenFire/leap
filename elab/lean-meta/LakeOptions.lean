import Lean
import Lake.Load.Workspace
-- Lake's DSL elaborators are builtin (`builtin_command_elab`): a `lakefile.lean` without Lake's cached configuration
-- elaborates with those this program links and initializes.
import Lake.DSL

open Lean Lake

/-- Resolve each build target's effective options in the same workspace Lake uses to build it, and whether Lake
precompiles it. -/
unsafe def main (args : List String) : IO Unit := do
  let [targets, installPath] := args | throw <| IO.userError "expected the build module list and toolchain prefix"
  let sysroot := System.FilePath.mk installPath
  initSearchPath (System.FilePath.mk ((← IO.getEnv "LEAN_SYSROOT").getD installPath))
  enableInitializersExecution
  let frontend ← getOptionDecls
  let elan? ← findElanInstall?
  let install ← LeanInstall.get sysroot (collocated := true)
  let lean? ← if (← IO.getEnv "LAKE_OVERRIDE_LEAN").bind envToBool? |>.getD false then
    findLeanInstall?
  else
    pure (some install)
  let some lean := lean? | throw <| IO.userError "Lean installation not found"
  let lakeEnv ← (Lake.Env.compute (.ofLean install) lean elan?).toIO IO.userError
  let wsDir ← IO.currentDir
  -- Lake can create the manifest during load. Lock the workspace directory so
  -- concurrent resolvers cannot read that manifest while another writes it.
  let (ws?, log) ← do
    let dir ← IO.FS.Handle.mk wsDir .read
    dir.lock
    try
      (Lake.loadWorkspace { lakeEnv, wsDir }).run?
    finally
      dir.unlock
  let some ws := ws? | throw <| IO.userError s!"could not load Lake workspace {wsDir}: {log}"
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {wsDir}"
    let mut entries := #[]
    for (key, value) in mod.leanOptions.values do
      entries := entries.push <| Json.mkObj [
        ("name", key.toString), ("value", toJson value),
        ("frontend", frontend.contains (key.replacePrefix `weak .anonymous))]
    rows := rows.push (name, Json.mkObj [
      ("settings", Json.arr entries),
      ("package", toJson mod.pkg.id?),
      -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
      ("precompile", toJson mod.shouldPrecompile)])
  IO.println (Json.mkObj rows.toList).compress
