import Lake.Load.Workspace

open Lean Lake

/-- Resolve each build target's effective options in the same workspace Lake uses to build it. -/
unsafe def main (args : List String) : IO Unit := do
  let [targets] := args | throw <| IO.userError "expected the build module list"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let frontend ← getOptionDecls
  let (elan?, some lean, lake?) ← findInstall? | throw <| IO.userError "Lean installation not found"
  let lakeEnv ← (Lake.Env.compute (lake?.getD (.ofLean lean)) lean elan?).toIO IO.userError
  let wsDir ← IO.currentDir
  let (ws?, log) ← (Lake.loadWorkspace { lakeEnv, wsDir }).run?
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
      ("package", toJson mod.pkg.id?)])
  IO.println (Json.mkObj rows.toList).compress
