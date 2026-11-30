import Lean
import Lake.Load.Workspace
-- `Lake`, which a `lakefile.lean` imports: the program's images are the ones the lakefile's environment finds its
-- imports' entries in, and Lake's DSL elaborators are builtin (`builtin_command_elab`), linked and initialized here.
import Lake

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

/-- A module's effective options in the workspace Lake builds it in, each with whether the frontend declares it. -/
def settingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  Json.arr <| mod.leanOptions.values.toArray.map fun (key, value) => Json.mkObj [
    ("name", key.toString), ("value", toJson value),
    ("frontend", frontend.contains (key.replacePrefix `weak .anonymous))]

/-- Each build target's effective options in the same workspace Lake uses to build it, and whether Lake precompiles
it: the modules listed in the file `targets`. -/
unsafe def options (ws : Workspace) (targets : String) : IO Unit := do
  let frontend ← getOptionDecls
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    rows := rows.push (name, Json.mkObj [
      ("settings", settingsJ frontend mod),
      ("package", toJson mod.pkg.id?),
      -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
      ("precompile", toJson mod.shouldPrecompile)])
  IO.println (Json.mkObj rows.toList).compress

/-- The Lake targets `specs` (the root package's default targets when there are none), as `lake build` resolves a
target's name: an executable (its root module, and its file), a library (its modules: roots and globs), or a module.
Each with its JSON row: its `target`, its `modules`, and `exe`, its root and file, for an executable. -/
def resolveTargets (ws : Workspace) (specs : List String) : IO (Array (Json × Array Lake.Module)) := do
  -- A target's name as Lake's command line reads it (`lake exe testfloat-check`).
  let names := if specs.isEmpty then ws.root.defaultTargets.toList else specs.map stringToLegalOrSimpleName
  names.toArray.mapM fun name => do
    let row (mods : Array Lake.Module) (exe : Json) :=
      (Json.mkObj [("target", name.toString), ("modules", toJson (mods.map (·.name))), ("exe", exe)], mods)
    if let some exe := ws.findLeanExe? name then
      return row #[exe.root] (Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString)])
    if let some lib := ws.findLeanLib? name then
      return row (← lib.getModuleArray) Json.null
    if let some mod := ws.findTargetModule? name then
      return row #[mod] Json.null
    throw <| IO.userError s!"unknown target `{name}` in {ws.dir}"

/-- Whether building library `lib` takes more than its modules: targets it needs first (`needs`, `extraDepTargets`,
its package's) or what its modules' native code links (`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s). -/
def hasNatives (lib : LeanLib) : Bool :=
  !lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty || !lib.pkg.extraDepTargets.isEmpty ||
    !lib.moreLinkObjs.isEmpty || !lib.moreLinkLibs.isEmpty || !lib.pkg.externLibs.isEmpty

/-- The build plan's rows of `mod` and the workspace modules it imports, directly or not, that `done` lacks, in
import order: each module's name, source file, package, header as Lake's build reads it (`Lean.parseImports'`: whether
it is a module of the module system and its imports, those of the toolchain included) and options. A module is in
`done` once its row is in `rows`; `visiting` holds those whose imports are being visited, an import cycle. -/
partial def visit (ws : Workspace) (frontend : OptionDecls) (mod : Lake.Module)
    (visiting : NameSet) : StateT (NameSet × Array Json) IO Unit := do
  if (← get).1.contains mod.name then return
  if visiting.contains mod.name then
    throw <| IO.userError s!"import cycle at {mod.name}"
  let header ← Lean.parseImports' (← IO.FS.readFile mod.leanFile) mod.leanFile.toString
  for imp in header.imports do
    if let some dep := ws.findModule? imp.module then
      visit ws frontend dep (visiting.insert mod.name)
  let file ← IO.FS.realPath mod.leanFile
  modify fun (done, rows) => (done.insert mod.name, rows.push <| Json.mkObj [
    ("name", toJson mod.name), ("file", toJson file.toString), ("package", toJson mod.pkg.id?),
    ("module", toJson header.isModule), ("imports", toJson header.imports),
    ("settings", settingsJ frontend mod),
    -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
    ("precompile", toJson mod.shouldPrecompile)])

/-- The modules of the root package's libraries and its executables' roots: every module a target of it can take. -/
def rootModules (ws : Workspace) : IO (Array Lake.Module) := do
  let mut mods := ws.root.leanExes.map (·.root)
  for lib in ws.root.leanLibs do
    mods := mods ++ (← try lib.getModuleArray catch _ => pure #[])
  return mods

/-- The build plan of the Lake targets `specs` (`resolveTargets`), written to the file `out`: the root package, the
targets' rows, the rows of their modules and of the workspace modules those import, directly or not, in import order
(`visit`), then those of the other packages' modules that any module of the root package imports (`rootModules`), so
that the plan's modules of other packages, which the workspace's own modules build over, are the same whatever the
targets; and `natives`: the libraries of the planned modules that take more than them (`hasNatives`), with their
modules. A root package module whose header does not parse adds nothing (its build reports it). -/
unsafe def plan (ws : Workspace) (out : System.FilePath) (specs : List String) : IO Unit := do
  let frontend ← getOptionDecls
  let targets ← resolveTargets ws specs
  let visitAll : StateT (NameSet × Array Json) IO Unit := do
    for (_, mods) in targets do
      for mod in mods do
        visit ws frontend mod {}
  let (_, done, rows) ← visitAll.run ({}, #[])
  let root := toJson ws.root.id?
  let visitRoot : StateT (NameSet × Array Json) IO Unit := do
    for mod in ← rootModules ws do
      try visit ws frontend mod {} catch _ => pure ()
  let (_, _, all) ← visitRoot.run (done, rows)
  let others := (all.extract rows.size all.size).filter fun row => (row.getObjVal? "package").toOption != some root
  let done := others.foldl (init := done) fun done row =>
    match (row.getObjValAs? Name "name").toOption with
    | some name => done.insert name
    | none => done
  let rows := rows ++ others
  -- The environment Lake runs the workspace's programs in (`lake exe`, `lake env`): each variable set, or unset.
  let env := ws.augmentedEnvVars.map fun (name, value) => Json.arr #[toJson name, toJson value]
  -- The planned modules' libraries that take more than their modules (`hasNatives`), with those modules.
  let mut libs : Array (LeanLib × Array Name) := #[]
  for name in done.toList do
    let some mod := ws.findModule? name | continue
    unless hasNatives mod.lib do continue
    match libs.findIdx? fun (lib, _) => lib.pkg.baseName == mod.pkg.baseName && lib.name == mod.lib.name with
    | some i => libs := libs.modify i fun (lib, mods) => (lib, mods.push name)
    | none => libs := libs.push (mod.lib, #[name])
  let natives := libs.map fun (lib, mods) => Json.mkObj [("package", toJson lib.pkg.baseName),
    ("library", toJson lib.name), ("modules", toJson mods)]
  IO.FS.writeFile out (Json.mkObj [("root", toJson ws.root.id?), ("targets", Json.arr (targets.map (·.1))),
    ("modules", Json.arr rows), ("env", Json.arr env), ("natives", Json.arr natives)]).compress

/-- The libraries the file `libraries` lists, a line `PACKAGE LIBRARY` each: each one's extra dependency targets built
(its `extraDep` facet: `needs`, `extraDepTargets`, its package's), and what its precompiled modules' native code links
(`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s as static libraries) built, by Lake's build of the
workspace; written to the file `out`, a row per library: its package and name, `objects` and `libraries`. -/
unsafe def natives (ws : Workspace) (libraries out : System.FilePath) : IO Unit := do
  let libs ← (← IO.FS.lines libraries).mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"{libraries}: a line is a package and a library"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := p.leanLibs.find? (·.name.toString == lib) | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  let rows ← ws.runBuild do
    -- Each in its package, as Lake's own build of the library: its targets' inputs are that package's.
    let jobs ← libs.mapM fun lib => withCurrPackage lib.pkg do
      let dep ← lib.extraDep.fetch
      let objs ← lib.moreLinkObjs.mapM (·.fetchIn lib.pkg)
      let externs ← lib.pkg.externLibs.mapM (·.static.fetch)
      let dynlibs ← lib.moreLinkLibs.mapM (·.fetchIn lib.pkg)
      let objs := Job.collectArray (objs ++ externs) "natives:objects"
      let dynlibs := Job.collectArray dynlibs "natives:libraries"
      let job ← dep.bindM (sync := true) fun _ => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure <| Json.mkObj [("package", toJson lib.pkg.baseName), ("library", toJson lib.name),
            ("objects", toJson (os.map (·.toString))), ("libraries", toJson (ls.map (·.path.toString)))]
      return job
    return Job.collectArray jobs "natives"
  IO.FS.writeFile out (Json.arr rows).compress

/-- `leap-lake-options options TARGETS PREFIX`: the options of the modules the file TARGETS lists (`options`);
`leap-lake-options plan OUT PREFIX TARGET…`: the build plan of the Lake targets in the file OUT (`plan`);
`leap-lake-options natives LIBRARIES OUT PREFIX`: the native inputs of the libraries the file LIBRARIES lists, built,
in the file OUT (`natives`). PREFIX is the toolchain's installation. -/
unsafe def main : List String → IO Unit
  | ["options", targetList, installPath] => do options (← loadWorkspaceHere installPath) targetList
  | "plan" :: out :: installPath :: specs => do plan (← loadWorkspaceHere installPath) out specs
  | ["natives", libraries, out, installPath] => do natives (← loadWorkspaceHere installPath) libraries out
  | _ => throw <| IO.userError "expected `options TARGETS PREFIX`, `plan OUT PREFIX TARGET…` or `natives LIBRARIES OUT PREFIX`"
