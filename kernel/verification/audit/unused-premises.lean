import Lean

/-!
# Unused premises of elaborated theorems (advisory)

Imports the modules named by `SCAN_MODULES` (space-separated) and walks every theorem of the project's libraries
(`projectRoots`, by a declaring module's first name component) among them: the leading lambdas of its value, after
beta reduction and removal of dead `let`/`have` bindings and metadata, against the leading binders of its type. A
binder is reported when its type is a proposition and its variable occurs neither in the rest of the value, nor in the
later binder types or the conclusion. That covers a named binder, `_x`, a hypothesis kept only by `have _ := h` or
`let _ := h`, and an anonymous arrow premise introduced as `_`. Binders nested in the conclusion are out of scope, and
the walk ends where the type stops being a syntactic `∀` or the value stops being a lambda. A theorem whose type is a
definition (`kernel_consistent : KernelConsistentStmt`) is not walked at all, since aliases are not unfolded, and
binders a proof introduces inside an `induction`'s cases are not examined: no row for such a theorem says nothing
about its premises. fixtures/unused-premises.py is its control.

Run as `SCAN_MODULES='Layered ReleaseAudit.Statement' lake env lean ../audit/unused-premises.lean` from the refinement
root. Output (TSV on stdout), one row per site keyed by declaration and binder position:

    UNUSED <module> <declaration> <position> <binder> <line> <open> <generated>

`position` counts the leading binders from 0; `line` is the declaration's first source line (0 when it has none);
`open` is `open` when the declaration reaches `sorryAx` through the project's constants, else `proved`; `generated` is
`generated` for a declaration without source ranges of its own (auxiliary and equation lemmas) or in the extracted
`Kernel` library, else `source`. A theorem the walk cannot process is a row `FAILED <module> <declaration> <message>`.
The last line is `SCANNED <theorems> <sites> <failures>`. This is a review aid, not a gate.
-/

open Lean Meta

def projectRoots : List Name :=
  [`Kernel, `KernelModel, `SessionTheory, `ImageTheory, `ModuleTheory, `Model, `LeapRefinement, `TransferProofs,
   `Layered, `ReleaseAudit, `Metalean]

/-- The value with every beta redex reduced, every `let`/`have` whose variable its body does not use removed, and
metadata dropped. Removal only drops occurrences, so a variable absent before is absent after. -/
def clean (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    match e with
    | .mdata _ b => return .done b
    | .letE _ _ _ b _ => return if b.hasLooseBVar 0 then .done e else .done (b.lowerLooseBVars 1 1)
    | .app .. => return if e.getAppFn.isLambda then .visit e.headBeta else .done e
    | _ => return .done e)

/-- The positions and names of the unused propositional leading binders. `ty` is instantiated as the walk descends;
`val` keeps its loose bound variables, of which index 0 is the current binder. -/
partial def unusedBinders (ty val : Expr) (pos : Nat) (acc : Array (Nat × Name)) : MetaM (Array (Nat × Name)) := do
  match ty.consumeMData, val with
  | .forallE n d b bi, .lam _ _ body _ =>
    let unused := !b.hasLooseBVar 0 && !body.hasLooseBVar 0
    withLocalDecl n bi d fun x => do
      let acc ← if unused && (← isProp d) then pure (acc.push (pos, n)) else pure acc
      unusedBinders (b.instantiate1 x) body (pos + 1) acc
  | _, _ => return acc

def ownConstants (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => .anonymous

/-- The project's constants that reach `sorryAx` through project constants. -/
def openConstants (env : Environment) (project : Array Name) : NameSet := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut todo := #[]
  let mut reached : NameSet := {}
  let inProject : NameSet := project.foldl (·.insert ·) {}
  for n in project do
    let some ci := env.find? n | continue
    for m in ownConstants ci do
      if m == ``sorryAx then
        if !reached.contains n then
          reached := reached.insert n
          todo := todo.push n
      else if inProject.contains m then
        users := users.insert m ((users.getD m #[]).push n)
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    for u in users.getD n #[] do
      if !reached.contains u then
        reached := reached.insert u
        todo := todo.push u
  return reached

def scan : MetaM Unit := do
  let env ← getEnv
  let project := env.constants.fold (init := #[]) fun acc n _ =>
    if projectRoots.contains (moduleOf env n).getRoot then acc.push n else acc
  let opened := openConstants env project
  let mut theorems := 0
  let mut sites := 0
  let mut failures := 0
  for n in project.qsort Name.lt do
    let some (.thmInfo info) := env.find? n | continue
    theorems := theorems + 1
    let result ← tryCatchRuntimeEx (do pure (Except.ok (← unusedBinders info.type (← clean info.value) 0 #[])))
      fun e => pure (Except.error e)
    let found ← match result with
      | .ok found => pure found
      | .error e => do
        IO.println s!"FAILED\t{moduleOf env n}\t{n}\t{← e.toMessageData.toString}"
        failures := failures + 1
        continue
    if found.isEmpty then continue
    let ranges ← findDeclarationRanges? n
    let line := ranges.map (·.range.pos.line) |>.getD 0
    let generated := ranges.isNone || (moduleOf env n).getRoot == `Kernel
    for (pos, binder) in found do
      sites := sites + 1
      IO.println s!"UNUSED\t{moduleOf env n}\t{n}\t{pos}\t{binder.eraseMacroScopes}\t{line}\t\
        {if opened.contains n then "open" else "proved"}\t{if generated then "generated" else "source"}"
  IO.println s!"SCANNED\t{theorems}\t{sites}\t{failures}"

unsafe def scanRequested : IO Unit := do
  let some modules ← IO.getEnv "SCAN_MODULES" | throw <| IO.userError "SCAN_MODULES is not set"
  let imports := (modules.splitOn " ").filter (· ≠ "") |>.map fun m => ({ module := m.toName } : Import)
  if imports.isEmpty then throw <| IO.userError "SCAN_MODULES names no module"
  let env ← importModules imports.toArray {}
  -- Proof terms nest deeply: the recursion limit, here and in any `withOptions`, is far above the default.
  let ctx : Core.Context := { fileName := "<unused-premises>", fileMap := default, maxHeartbeats := 0,
                               options := maxRecDepth.set {} 1000000, maxRecDepth := 1000000 }
  discard <| (scan.run' {} {}).toIO ctx { env }

#eval scanRequested
