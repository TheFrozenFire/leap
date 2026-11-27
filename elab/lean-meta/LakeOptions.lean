import Lean
import Lake.Load.Workspace
-- Lake's DSL elaborators are builtin (`builtin_command_elab`): a `lakefile.lean` without Lake's cached configuration
-- elaborates with those this program links and initializes.
import Lake.DSL

open Lean Lake

/-- The workspace in the current directory as Lake loads it, with the toolchain installed at `installPath`. -/
unsafe def loadWorkspaceHere (installPath : String) : IO Workspace := do
  let sysroot := System.FilePath.mk installPath
  initSearchPath (System.FilePath.mk ((← IO.getEnv "LEAN_SYSROOT").getD installPath))
  enableInitializersExecution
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
  return ws

/-- Each build target's effective options in the same workspace Lake uses to build it, and whether Lake precompiles
it: the modules listed in the file `targets`. -/
unsafe def options (ws : Workspace) (targets : String) : IO Unit := do
  let frontend ← getOptionDecls
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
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

/-- The Lake targets `specs` (the root package's default targets when there are none), as `lake build` resolves a
target's name: an executable (its root module, and its file), a library (its modules: roots and globs), or a module.
One JSON object per target: its `modules`, and `exe`, its root and file, for an executable. -/
unsafe def targets (ws : Workspace) (specs : List String) : IO Unit := do
  -- A target's name as Lake's command line reads it (`lake exe testfloat-check`).
  let names := if specs.isEmpty then ws.root.defaultTargets.toList else specs.map stringToLegalOrSimpleName
  let rows ← names.toArray.mapM fun name => do
    if let some exe := ws.findLeanExe? name then
      return Json.mkObj [("target", name.toString), ("modules", toJson #[exe.root.name]),
        ("exe", Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString)])]
    if let some lib := ws.findLeanLib? name then
      let mods ← lib.getModuleArray
      return Json.mkObj [("target", name.toString), ("modules", toJson (mods.map (·.name))), ("exe", Json.null)]
    if let some mod := ws.findTargetModule? name then
      return Json.mkObj [("target", name.toString), ("modules", toJson #[mod.name]), ("exe", Json.null)]
    throw <| IO.userError s!"unknown target `{name}` in {ws.dir}"
  IO.println (Json.arr rows).compress

/-- `leap-lake-options options TARGETS PREFIX`: the options of the modules the file TARGETS lists (`options`);
`leap-lake-options targets PREFIX TARGET…`: the modules and executables of the Lake targets (`targets`). PREFIX is the
toolchain's installation. -/
unsafe def main : List String → IO Unit
  | ["options", targetList, installPath] => do options (← loadWorkspaceHere installPath) targetList
  | "targets" :: installPath :: specs => do targets (← loadWorkspaceHere installPath) specs
  | _ => throw <| IO.userError "expected `options TARGETS PREFIX` or `targets PREFIX TARGET…`"
