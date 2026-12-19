import Lean

open Lean Elab Command

/-- Logs ONLY when the command already has an error (including a kernel refusal).
    Speculative linting that retries only when a linter logged something misses this. -/
def errOnlyLinter : Linter where
  run stx := do
    if (← get).messages.hasErrors then
      logInfoAt stx "ERR_ONLY_LINTER_SAW_ERROR"

/-- Mutates an `IO.Ref` without logging anything, counting commands with vs without errors. -/
initialize lintCounts : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

def silentRefLinter : Linter where
  run _ := do
    let hasErr := (← get).messages.hasErrors
    lintCounts.modify fun (ok, err) => if hasErr then (ok, err + 1) else (ok + 1, err)

/-- Checks that a later command's declaration does not leak into the deferred linter's environment. -/
def envLeakLinter : Linter where
  run stx := do
    if (← getEnv).contains `laterDecl && !(← getEnv).contains `afterLaterDecl then
      if stx.prettyPrint.pretty.startsWith "def earlierDecl" then
        logInfoAt stx "ENV_LEAKED_LATER_DECL"

/-- Stateful linter recording `hasErrors` across consecutive commands in order. -/
initialize histLinter : StatefulLinter (Array Bool) Unit ←
  registerStatefulLinter (init := (#[] : Array Bool)) (τ := Unit)
    (post := fun stx prev _ _ _ => do
      let next := prev.push (← get).messages.hasErrors
      if stx.prettyPrint.pretty.startsWith "def checkHist" then
        logInfoAt stx m!"HIST={next}"
      return next)

/-- Forwarded command logging a direct Lean snapshot task (`logSnapshotTask`). -/
elab "childInfo" : command => do
  let act ← Lean.Elab.Command.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo "CHILD_SNAP_TASK") none
  Lean.Elab.Command.logSnapshotTask (.finished none (← act ()))

/-- Forwarded command seeding `messages.loggedKinds` with `` `probeKind ``. -/
elab "seedLoggedKind" : command =>
  modify fun s => { s with messages := { s.messages with loggedKinds := s.messages.loggedKinds.insert `probeKind } }

/-- Linter verifying `loggedKinds` survived message splicing. -/
def loggedKindLinter : Linter where
  run stx := do
    if (← get).messages.loggedKinds.contains `probeKind then
      logInfoAt stx "LOGGED_KIND_PRESERVED"

initialize
  addLinter errOnlyLinter
  addLinter silentRefLinter
  addLinter envLeakLinter
  addLinter loggedKindLinter
