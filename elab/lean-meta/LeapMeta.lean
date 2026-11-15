module

public import Lean
public import Lean.Compiler.Options

/-!
Entry points of leap-elab's meta layer (`elab/META.md`), compiled by stock Lean to IR and run by its
interpreter. The environment, metavariable context and local context they receive are the engine's handles;
these functions only set up Lean's monad stack around a tactic elaborator.
-/

public section

namespace Leap
open Lean Elab Meta

/-- Source option literals applied to the caller's option snapshot, in scope order. -/
def scopeOptions (base : Options) (entries : Array (String × String)) : IO Options := do
  let mut opts := base
  for (key, literal) in entries do
    let name := key.toName
    let decl ← getOptionDecl name
    let value ← match decl.defValue with
      | .ofBool _ =>
        if literal == "true" then pure (.ofBool true)
        else if literal == "false" then pure (.ofBool false)
        else throw <| IO.userError s!"option `{name}` expects a Boolean literal, got {literal}"
      | .ofNat _ =>
        match Syntax.decodeNatLitVal? literal with
        | some n => pure (.ofNat n)
        | none => throw <| IO.userError s!"option `{name}` expects a natural number literal, got {literal}"
      | .ofString _ =>
        match Syntax.decodeStrLit literal with
        | some s => pure (.ofString s)
        | none => throw <| IO.userError s!"option `{name}` expects a string literal, got {literal}"
      | _ => throw <| IO.userError s!"option `{name}` cannot be configured with a source literal"
    opts := opts.insert name value
  return opts

/-- The options inherited by native elaboration re-entered from Lean. -/
def coreOptions (ctx : Core.Context) : Options := ctx.options

def commandOptions (s : Command.State) : Options := s.scopes.head!.opts

/-- The text of message `m` in environment `env` with options `opts`, which its lazy parts read. -/
def msgString (env : Environment) (opts : Options) (m : MessageData) : IO String :=
  (MessageData.withContext { env, mctx := {}, lctx := {}, opts } m).toString

/-- The heartbeat count the running command's budget starts from (`Core.Context.initHeartbeats`), the engine's. -/
@[extern "leap_init_heartbeats"] opaque initHeartbeats : Unit → Nat

/-- The native elaborator's declaration name generator (`Core.State.auxDeclNGen`), which Lean code run on its behalf
continues. -/
@[extern "leap_aux_decl_ngen"] opaque auxDeclNGen : BaseIO DeclNameGenerator

/-- Give the native elaborator the declaration name generator a run leaves (`Core.SavedState.restore` keeps it, so a
failed run's too). -/
@[extern "leap_set_aux_decl_ngen"] opaque setAuxDeclNGen : DeclNameGenerator → BaseIO Unit

/-- The error messages `s` logged. -/
def loggedErrors (s : Core.State) (opts : Options) : IO (List String) := do
  let mut messages := s.messages.toList
  for task in s.snapshotTasks do
    for snapshot in task.task.get.getAll do
      messages := messages ++ snapshot.diagnostics.msgLog.toList
  messages.filterMapM fun m =>
    if m.severity == .error then some <$> msgString s.env opts m.data else pure none

/-- What a run that threw `ex` reports: an abort comes after its error is logged, which Lean's command elaborator
reports (it drops the abort), so the logged errors; otherwise `ex`'s message. -/
def runError (s : Core.State) (opts : Options) (ex : Exception) : IO String := do
  if let .internal id _ := ex then
    if Lean.Elab.isAbortExceptionId id then
      let msgs ← loggedErrors s opts
      unless msgs.isEmpty do return String.intercalate "\n" msgs
    return s!"internal exception {← id.getName}"
  msgString s.env opts ex.toMessageData

/-- The file the build elaborates and its text's `FileMap`, which Lean code reads as `getFileName` and `getFileMap`. -/
initialize fileRef : IO.Ref (String × FileMap) ← IO.mkRef ("<leap>", default)

/-- The file Lean code runs in: `fileName`, whose text is `input`. -/
def setFile (fileName input : String) : IO Unit :=
  fileRef.set (fileName, FileMap.ofString input)

/-- How many commands Lean code (`elabCommand`) has the native elaborator running, and the messages other than
errors the runs on their behalf logged, which their Lean caller's message log takes (`#guard_msgs` reads it). -/
initialize forwardDepth : IO.Ref Nat ← IO.mkRef 0
initialize forwarded : IO.Ref (Array Message) ← IO.mkRef #[]

/-- A run's options: terms in messages printed raw (`pp.raw`), as only the build reports them, unless the messages
go to a Lean caller's log. -/
def runOptions (opts : Options) : BaseIO Options := do
  return if (← forwardDepth.get) > 0 then opts else opts.setBool `pp.raw true

/-- The messages other than errors in `log`, kept for the Lean caller when a command runs on its behalf. They are
formatted now, in the environment they were logged in: Lean's environments are values, while the module environment
Lean code sees changes with the native scope (`end` deactivates scoped delaborators). -/
def forwardMessages (log : MessageLog) : IO Unit := do
  if (← forwardDepth.get) > 0 then
    let msgs ← (log.toList.filter (·.severity != .error)).mapM fun m =>
      return { m with data := .ofFormat (← m.data.format) }
    forwarded.modify (· ++ msgs.toArray)

/-- Start running a command for Lean code: the forwarded log's size, from which `endForward` takes. -/
def beginForward (_ : Unit) : BaseIO Nat := do
  forwardDepth.modify (· + 1)
  return (← forwarded.get).size

/-- End running a command for Lean code: the messages forwarded since `start` logged in `s`. -/
def endForward (s : Command.State) (start : Nat) : BaseIO Command.State := do
  forwardDepth.modify (· - 1)
  let all ← forwarded.get
  forwarded.set (all.extract 0 start)
  return { s with messages := (all.extract start all.size).foldl (·.add ·) s.messages }

/-- Log `msg` as an error at `ref`, as `elabCommand`'s `withLogging` logs the error of a command it elaborates. -/
def logCommandError (ref : Syntax) (msg : String) : Command.CommandElabM Unit :=
  logErrorAt ref msg

/-- Log at `ref` the error `addDecl` raises for a kernel exception (`throwKernelException`): the constructor of
`Kernel.Exception` numbered `kind`, its name, terms (over the local context `lctx`) and message. A declaration type
mismatch is a definition's (`toMessageData` reads its name and type). The message is made at once, in the
environment that has the kernel's provisional constants. -/
def logKernelException (ref : Syntax) (env : Environment) (lctx : LocalContext) (kind : Nat) (names : Array Name)
    (exprs : Array Expr) (msg : String) : Command.CommandElabM Unit := do
  let env := env.toKernelEnv
  let n := names.getD 0 .anonymous
  let e (i : Nat) : Expr := exprs.getD i default
  let decl : DefinitionVal := { name := n, levelParams := [], type := e 0, value := e 0, hints := .opaque, safety := .safe }
  let ex : Kernel.Exception := match kind with
    | 0 => .unknownConstant env n
    | 1 => .alreadyDeclared env n
    | 2 => .declTypeMismatch env (.defnDecl decl) (e 1)
    | 3 => .declHasMVars env n (e 0)
    | 4 => .declHasFVars env n (e 0)
    | 5 => .funExpected env lctx (e 0)
    | 6 => .typeExpected env lctx (e 0)
    | 7 => .letTypeMismatch env lctx n (e 0) (e 1)
    | 8 => .exprTypeMismatch env lctx (e 0) (e 1)
    | 9 => .appTypeMismatch env lctx (e 0) (e 1) (e 2)
    | 10 => .invalidProj env lctx (e 0)
    | 11 => .thmTypeIsNotProp env n (e 0)
    | 12 => .other msg
    | 13 => .deterministicTimeout
    | 14 => .excessiveMemory
    | 15 => .deepRecursion
    | _ => .interrupted
  -- With the command's context and naming context, as `logErrorAt` gives them to a message (`addMessageContext`,
  -- `logMessage`).
  let msg ← addMessageContext (ex.toMessageData (← getOptions))
  let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls } msg
  logErrorAt ref (← msg.toString)

/-- Marks `r` as the term state of the running `runTerm` or `runTactic`: the synthetic metavariables pending in it
are the native caller's. The meta host implements it (the body reads `r` so that the compiled function keeps it). -/
@[noinline] opaque termStateRoot (r : IO.Ref Term.State) : BaseIO Unit := discard r.get

/-- `termStateRoot` on the term state running. -/
def markTermStateRoot : TermElabM Unit := fun _ r => (termStateRoot r : MetaM Unit)

/-- The info trees the latest run of Lean code recorded (its `InfoState`, holes filled in), for the native
elaborator to take into its own. -/
initialize infoTreesOut : IO.Ref (Array Elab.InfoTree) ← IO.mkRef #[]

def setInfoTreesOut (s : Elab.InfoState) : IO Unit :=
  infoTreesOut.set (s.trees.toArray.map (·.substitute s.assignment))

def takeInfoTrees (_ : Unit) : IO (Array Elab.InfoTree) :=
  infoTreesOut.modifyGet fun ts => (ts, #[])

/-- Run the tactic elaborator `tac` on `stx` with goals `goals`: the goals left, the metavariable context, the
next macro scope and the trace messages, or the error message. Fresh names start with `namePrefix`, distinct for
each run; `traces` names the trace classes to enable. The environment the tactic leaves is checked to be one. Messages print terms raw (`pp.raw`): their text is only
reported, and the delaborator would need the unexpanders of the whole import closure. -/
def runTactic (tac : Tactic.Tactic) (stx : Syntax) (env : Environment) (opts : Options) (traces : List Name) (mainModule currNamespace : Name)
    (openDecls : List OpenDecl) (lctx : LocalContext) (localInstances : LocalInstances) (mctx : MetavarContext)
    (goals : List MVarId) (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String (List MVarId × MetavarContext × Nat × String)) := do
  let opts := traces.foldl (fun o c => o.setBool (`trace ++ c) true) (← runOptions opts)
  let (fileName, fileMap) ← fileRef.get
  let coreCtx : Core.Context := {
    fileName, fileMap, options := opts, currNamespace, openDecls,
    maxHeartbeats := Core.getMaxHeartbeats opts, initHeartbeats := initHeartbeats (),
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix }, auxDeclNGen := ← auxDeclNGen }
  -- An error the tactic throws is caught here, so that the traces it left are reported with it; internal
  -- exceptions (`unsupportedSyntax`) go on.
  -- Runtime exceptions (a heartbeat timeout) are caught too.
  let x : Tactic.TacticM (Except Exception (List MVarId)) :=
    tryCatchRuntimeEx (do
      tac stx
      return .ok (← Tactic.getUnsolvedGoals))
    fun ex => do
      if let .internal id _ := ex then
        unless Lean.Elab.isAbortExceptionId id do throw ex
      return .error ex
  let m : TermElabM (Except Exception (List MVarId)) := do
    markTermStateRoot
    x.run { elaborator := .anonymous } |>.run' { goals }
  let r ← ((m.run' {}).run { lctx, localInstances } { mctx }).toIO coreCtx coreState |>.toBaseIO
  match r with
  | .ok ((gs?, ms), s) =>
    setAuxDeclNGen s.auxDeclNGen
    setInfoTreesOut s.infoState
    let traceMsgs ← s.traceState.traces.toList.mapM fun t => t.msg.toString
    let gs ← match gs? with
      | .ok gs => pure gs
      | .error ex =>
        let msg ← runError s opts ex
        return .error (if traces.isEmpty then msg else msg ++ "\n[traces]\n" ++ String.intercalate "\n" traceMsgs)
    forwardMessages s.messages
    -- The lookup checks that the environment the tactic leaves is one (the meta layer's lookups trap on
    -- anything else).
    unless s.env.contains ``Nat do
      return .error "the environment the tactic leaves lacks Nat"
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> msgString s.env opts m.data else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok (gs, ms.mctx, s.nextMacroScope, String.intercalate "\n" traceMsgs)
  | .error e => return .error (toString e)

/-- A synthetic metavariable the term elaborator left pending (`Term.State.syntheticMVars`), for the caller to take
up as its own: the metavariable as an expression, and what its kind needs. -/
inductive PendingOut where
  | typeClass (mvar : Expr)
  | coe (mvar : Expr) (expectedType e : Expr)
  | tactic (mvar : Expr) (code : Syntax) (delayOnMVars : Bool)
  | postponed (mvar : Expr) (stx : Syntax)

/-- What `runTerm` gives: the term with the metavariable context, the next macro scope, the trace messages, the
universe names and the pending synthetic metavariables (in registration order), or that the elaborator postpones
or rejects the syntax. -/
inductive TermResult where
  | term (e : Expr) (mctx : MetavarContext) (nextMacroScope : Nat) (traces : String) (levelNames : List Name)
      (pending : Array PendingOut)
  | postponed
  | unsupported

/-- The synthetic metavariables pending in `ts` (`Term.State.pendingMVars`), in registration order. -/
def pendingOuts (ts : Term.State) : Array PendingOut :=
  ts.pendingMVars.reverse.toArray.filterMap fun m => ts.syntheticMVars.get? m |>.map fun d =>
    match d.kind with
    | .typeClass .. => .typeClass (.mvar m)
    | .coe _ expectedType e .. => .coe (.mvar m) expectedType e
    | .tactic code _ _ delayOnMVars => .tactic (.mvar m) code delayOnMVars
    | .postponed .. => .postponed (.mvar m) d.stx

/-- The synthetic metavariables pending in the term state, taken out of it for the native synthesis loop, which
synthesizes them with its own. -/
def takePending : TermElabM (Array PendingOut) := do
  let ts ← get
  set { ts with pendingMVars := [] }
  return pendingOuts ts

/-- Run the term elaborator `elabFn` on `stx` with expected type `expectedType?` in the local context `lctx`, its
universe names `levelNames` (`Term.State.levelNames`, the latest first), the synthetic metavariables it leaves
pending given back rather than synthesized, as the caller's elaboration continues: what `TermResult` says, or the
error message. As `runTactic` otherwise. -/
def runTerm (elabFn : Term.TermElab) (stx : Syntax) (expectedType? : Option Expr) (env : Environment) (opts : Options)
    (traces : List Name) (mainModule currNamespace : Name) (openDecls : List OpenDecl) (lctx : LocalContext)
    (localInstances : LocalInstances) (mctx : MetavarContext) (nextMacroScope : Nat) (namePrefix : Name)
    (levelNames : List Name) (mayPostpone : Bool) :
    IO (Except String TermResult) := do
  let opts := traces.foldl (fun o c => o.setBool (`trace ++ c) true) (← runOptions opts)
  let (fileName, fileMap) ← fileRef.get
  let coreCtx : Core.Context := {
    fileName, fileMap, options := opts, currNamespace, openDecls,
    maxHeartbeats := Core.getMaxHeartbeats opts, initHeartbeats := initHeartbeats (),
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix }, auxDeclNGen := ← auxDeclNGen }
  let x : TermElabM (Except Exception (Option Expr ⊕ Unit)) :=
    tryCatchRuntimeEx (do
      markTermStateRoot
      let e ← elabFn stx expectedType?
      return .ok (.inl (some (← instantiateMVars e))))
    fun ex => do
      if let .internal id _ := ex then
        if id == postponeExceptionId then return .ok (.inl none)
        if id == unsupportedSyntaxExceptionId then return .ok (.inr ())
        unless Lean.Elab.isAbortExceptionId id do throw ex
      return .error ex
  let r ← ((x.run { mayPostpone } { levelNames }).run { lctx, localInstances } { mctx }).toIO coreCtx coreState |>.toBaseIO
  match r with
  | .ok (((e?, ts), ms), s) =>
    setAuxDeclNGen s.auxDeclNGen
    setInfoTreesOut s.infoState
    let traceMsgs ← s.traceState.traces.toList.mapM fun t => t.msg.toString
    let e? ← match e? with
      | .ok (.inl e?) => pure e?
      | .ok (.inr ()) => return .ok .unsupported
      | .error ex =>
        let msg ← runError s opts ex
        return .error (if traces.isEmpty then msg else msg ++ "\n[traces]\n" ++ String.intercalate "\n" traceMsgs)
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> msgString s.env opts m.data else pure none
      return .error (String.intercalate "\n" msgs)
    forwardMessages s.messages
    return .ok <| match e? with
      | some e => .term e ms.mctx s.nextMacroScope (String.intercalate "\n" traceMsgs) ts.levelNames (pendingOuts ts)
      | none => .postponed
  | .error e => return .error (toString e)

/-! Simprocs of a native simp run: the sets a `simp` call uses, and what a simproc it calls back runs in. -/

/-- `x` in a Core context with `env` and `opts`, its error as text. -/
def runCoreIO (x : CoreM α) (env : Environment) (opts : Options) : IO (Except String α) := do
  let (fileName, fileMap) ← fileRef.get
  match ← (x.toIO { fileName, fileMap, options := opts } { env }).toBaseIO with
  | .ok (a, _) => return .ok a
  | .error e => return .error (toString e)

/-- The simprocs a `simp` call uses, as Lean's `mkSimpContext` and `elabSimpArgs` compute them: the default simprocs
unless `simp only`, those of the simp sets `sets` among its arguments, and the simprocs `listed` among them added
(post unless `↓`). The native run leaves out the erased ones. -/
def simprocsArray (useDefault : Bool) (sets : Array Name) (listed : Array (Name × Bool))
    (env : Environment) (opts : Options) : IO (Except String Simp.SimprocsArray) :=
  runCoreIO (do
    let base ← if useDefault then Simp.getSimprocs else pure {}
    let mut ss : Simp.SimprocsArray := #[base]
    for s in sets do
      if let some ext ← Simp.getSimprocExtension? s then
        ss := ss.push (← ext.getSimprocs)
    for (n, post) in listed do
      ss ← ss.add n post
    return ss) env opts

/-- Whether `n` is a simproc (`Simp.isSimproc`: its declaration has keys, or it is a builtin one). -/
def isSimprocDecl (n : Name) (env : Environment) (opts : Options) : IO Bool := do
  IO.ofExcept (← runCoreIO (Simp.isSimproc n) env opts)

/-- The `Simp.Config` of a native simp run: Lean's default (`Simp.neutralConfig` when `neutral`) with the run's
settings. -/
def simpConfig (neutral useDsimp failIfUnchanged' zetaDelta' iota' contextual' unfoldPartialApp' decide' arith' : Bool)
    (maxSteps' maxDischargeDepth' : Nat) : Simp.Config :=
  let c : Simp.Config := if neutral then Simp.neutralConfig else {}
  let c := { c with maxSteps := maxSteps', maxDischargeDepth := maxDischargeDepth', «dsimp» := useDsimp }
  let c := { c with failIfUnchanged := failIfUnchanged', zetaDelta := zetaDelta', iota := iota' }
  let c := { c with contextual := contextual', unfoldPartialApp := unfoldPartialApp' }
  { c with «decide» := decide', arith := arith' }

/-- The `pre` step (`kind` 0) or `post` step of the native simp run whose callback runs, on `e`. The host replaces
it; the body uses every argument so that the compiler keeps them all. -/
@[noinline] opaque nativeSimpStep (kind : Nat) (e : Expr) : Simp.SimpM Simp.Step := do
  if kind == 0 then return .continue else return .visit (← Simp.simp e)

/-- The discharger of the native simp run whose callback runs, on `e` (the host replaces it, as `nativeSimpStep`). -/
@[noinline] opaque nativeDischarge (e : Expr) : Simp.SimpM (Option Expr) := do
  return (← Simp.simp e).proof?

/-- The methods of a native simp run's callbacks: its `pre` and `post` steps and its discharger. `Simp.simp` and
`Simp.dsimp` with these methods continue the run too. -/
def nativeMethods : Simp.Methods :=
  { pre := nativeSimpStep 0, post := nativeSimpStep 1, discharge? := nativeDischarge }

/-- The instances Lean code brought into force in a scope it pushed on `env`'s instance extension, with their
priorities: local ones (`classical`: `pushScope`, then `addInstance Classical.propDecidable .local 10`) and scoped
ones it activated (`open Classical in`: `pushScope`, then `activateScoped`). Those of the innermost level of its state
stack that the level below lacks: a global instance reaches every level. -/
def addedScopeInstances (env : Environment) : Array (Name × Nat) :=
  match (Meta.instanceExtension.ext.getState env).stateStack with
  | top :: below :: _ =>
    top.state.instanceNames.foldl (init := #[]) fun acc n e =>
      if !below.state.instanceNames.contains n then acc.push (n, e.priority) else acc
  | _ => #[]

/-- What a simproc a native simp run calls back runs in (`SimpM` and below): the native run's methods, a
`Simp.Context` with `config` and the simp congruence theorems, a fresh `Simp.State`, and the Meta and Core contexts
and states `runTerm` makes, the Meta context as `SimpM.run` sets it (`withSimpContext`: reducible, `config`'s
`etaStruct`). -/
def simpCallbackEnv (config : Simp.Config) (env : Environment) (opts : Options) (mainModule currNamespace : Name)
    (openDecls : List OpenDecl) (lctx : LocalContext) (localInstances : LocalInstances) (mctx : MetavarContext)
    (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String (Simp.MethodsRef × Simp.Context × IO.Ref Simp.State × Meta.Context × IO.Ref Meta.State ×
      Core.Context × IO.Ref Core.State)) := do
  let (fileName, fileMap) ← fileRef.get
  let coreCtx : Core.Context := {
    fileName, fileMap, options := opts, currNamespace, openDecls,
    maxHeartbeats := Core.getMaxHeartbeats opts, initHeartbeats := initHeartbeats (),
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix }, auxDeclNGen := ← auxDeclNGen }
  let coreRef ← IO.mkRef coreState
  let metaRef ← IO.mkRef ({ mctx } : Meta.State)
  let mk : MetaM (Simp.Context × Meta.Context) := do
    let sctx ← (← Simp.mkContext config #[] (← getSimpCongrTheorems)).setLctxInitIndices
    withConfig (fun c => { c with etaStruct := config.etaStruct }) <| withReducible do
      return (sctx, ← read)
  match ← ((mk { lctx, localInstances } metaRef) coreCtx coreRef).toBaseIO with
  | .ok (sctx, metaCtx) =>
    return .ok (nativeMethods.toMethodsRef, sctx, ← IO.mkRef {}, metaCtx, metaRef, coreCtx, coreRef)
  | .error e => return .error (← e.toMessageData.toString)

/-- The exception `throwError msg` raises. -/
def mkError (msg : String) : Exception :=
  .error .missing (MessageData.ofFormat (.text msg))

/-- The internal exception caught when instance search waits for unresolved metavariables. -/
def mkStuckException (_ : Unit) : Exception :=
  .internal isDefEqStuckExceptionId

/-- The internal exception an elaborator throws to postpone (`tryPostpone`). -/
def mkPostponeException (_ : Unit) : Exception :=
  .internal postponeExceptionId

/-- The message of exception `e`. -/
def exceptionToString (e : Exception) : IO String :=
  e.toMessageData.toString

/-! Parsers written in Lean, which leap's parser runs through the meta layer (`elab/src/elab/lean_meta/parser.rs`).
The constructors of `ParserContext` and `SyntaxStack`'s fields are private, so contexts and states are built and
read here. -/

open Parser in
/-- Run `p` on `input` from `s` with the cacheable context `cc`. -/
def runParserFn (p : ParserFn) (input fileName : String) (env : Environment) (opts : Options) (currNamespace : Name)
    (tokens : TokenTable) (cc : CacheableParserContext) (s : ParserState) : ParserState :=
  let ictx := mkInputContext input fileName (normalizeLineEndings := false)
  (adaptCacheableContextFn (fun _ => cc) p).run ictx { env, options := opts, currNamespace } tokens s

open Parser in
/-- A parser state on `input`: the syntax stack, `lhsPrec`, the position, the error and the recovered errors, and
a fresh cache. -/
def parserState (input : String) (stack : SyntaxStack) (lhsPrec pos : Nat) (errorMsg : Option Error)
    (recovered : Array (String.Pos.Raw × SyntaxStack × Error)) : ParserState :=
  { stxStack := stack, lhsPrec, pos := ⟨pos⟩, cache := initCacheForInput input, errorMsg, recoveredErrors := recovered }

open Parser in
/-- The parts of a parser state `parserState` takes, but the cache. -/
def parserStateParts (s : ParserState) :
    SyntaxStack × Nat × Nat × Option Error × Array (String.Pos.Raw × SyntaxStack × Error) :=
  (s.stxStack, s.lhsPrec, s.pos.byteIdx, s.errorMsg, s.recoveredErrors)

open Parser in
/-- The parts of a parser context the meta layer's native parsers read: the input, the file name, the cacheable
context and the token table. -/
def parserContextParts (c : ParserContext) : String × String × CacheableParserContext × TokenTable :=
  (c.inputString, c.fileName, c.toCacheableParserContext, c.tokens)

open Parser in
/-- The cacheable context with these fields. -/
def cacheableContext (prec quotDepth : Nat) (suppressInsideQuot : Bool) (savedPos? : Option Nat)
    (forbiddenTks : Array String) : CacheableParserContext :=
  { prec, quotDepth, suppressInsideQuot, savedPos? := savedPos?.map (⟨·⟩), forbiddenTks }

open Parser in
/-- The fields of a cacheable context. -/
def cacheableContextParts (c : CacheableParserContext) : Nat × Nat × Bool × Option Nat × Array String :=
  (c.prec, c.quotDepth, c.suppressInsideQuot, c.savedPos?.map (·.byteIdx), c.forbiddenTks)

open Parser in
/-- The first tokens and the tokens of a parser's info. -/
def parserInfoParts (p : Parser) : FirstTokens × List Token :=
  (p.info.firstTokens, p.info.collectTokens [])

open Parser in
/-- The parser function of the meta layer's native parser `id` (replaced by the meta layer). -/
@[noinline] opaque nativeParserFn (id : Nat) (c : ParserContext) (s : ParserState) : ParserState := s

open Parser in
/-- The meta layer's native parser `id`, with the default info. -/
def nativeParser (id : Nat) : Parser :=
  { fn := nativeParserFn id }

/-- Run the command elaborator `cmd` on `stx` in the scope given by `currNamespace`, `openDecls`, `opts` and the native
scope's `public section`, `meta section` and `noncomputable section`: the environment it leaves, the next macro scope and its error
messages if it logged or threw any, or `none` when it rejects the syntax (`unsupportedSyntax`). Fresh names start with
`namePrefix`. A command that throws leaves the state it threw in, its exception logged, as Lean's command loop runs it
(`withLogging`). -/
def runCommand (cmd : Command.CommandElab) (stx : Syntax) (env : Environment) (opts : Options)
    (mainModule currNamespace : Name) (openDecls : List OpenDecl) (nextMacroScope : Nat) (namePrefix : Name)
    (isPublic isMeta isNoncomputable : Bool) :
    IO (Option (Environment × Nat × Option String)) := do
  let (fileName, fileMap) ← fileRef.get
  let ctx : Command.Context := {
    fileName, fileMap, quotContext? := mainModule, currMacroScope := nextMacroScope,
    snap? := none, cancelTk? := none }
  let s : Command.State := { Command.mkState env {} opts with
    scopes := [{ header := "", opts, currNamespace, openDecls, isPublic, isMeta, isNoncomputable }]
    nextMacroScope := nextMacroScope + 1, ngen := { namePrefix } }
  -- `false` when the elaborator rejects the syntax, whose state `elabCommandUsing` discards.
  let run : Command.CommandElabM Bool := try cmd stx; pure true catch ex =>
    if let .internal id _ := ex then
      if id == unsupportedSyntaxExceptionId then return false
    logException ex
    pure true
  match ← (run.run ctx |>.run s).toBaseIO with
  | .ok (false, _) => return none
  | .ok (true, s) =>
    setInfoTreesOut s.infoState
    forwardMessages s.messages
    let errors? ← if s.messages.hasErrors then
        let msgs ← s.messages.toList.filterMapM fun m =>
          if m.severity == .error then some <$> msgString s.env opts m.data else pure none
        pure (some (String.intercalate "\n" msgs))
      else pure none
    return some (s.env, s.nextMacroScope, errors?)
  | .error e => return some (env, nextMacroScope, some (← msgString env opts e.toMessageData))

/-! Records of what a command adds to extensions, in the format of the term-elab exporter's `meta` records
(`bench/term-elab/TermElab.lean`), which the engine takes up. -/

def nameToJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def keyToString : DiscrTree.Key → String
  | .const n a => s!"const:{n}:{a}"
  | .fvar .. => "fvar"
  | .lit (.natVal v) => s!"lit:{v}"
  | .lit (.strVal v) => s!"lit:{v.quote}"
  | .star => "*"
  | .other => "other"
  | .arrow => "arrow"
  | .proj s i n => s!"proj:{s}:{i}:{n}"

def scopeOf {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (Json.null, a)
  | .scoped ns a => (nameToJson ns, a)

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def reducibilityOfString : String → Except String ReducibilityStatus
  | "reducible" => pure .reducible
  | "semireducible" => pure .semireducible
  | "irreducible" => pure .irreducible
  | "implicitReducible" => pure .implicitReducible
  | "instanceReducible" => pure .instanceReducible
  | s => throw s!"a reducibility status {s}"

def record (fields : List (String × Json)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}") ++ "}"

/-- The entries `env` adds to scoped extension `ext` beyond those of `env₀`, oldest first. -/
def newEntries {α β σ} [Inhabited σ] (ext : ScopedEnvExtension α β σ) (env₀ env : Environment) :
    List (ScopedEnvExtension.Entry α) :=
  let n₀ := (ext.ext.getState env₀).newEntries.length
  let l := (ext.ext.getState env).newEntries
  (l.take (l.length - n₀)).reverse

/-- The simp sets, `norm_cast`'s three simp sets among them. -/
def simpSets : IO (Array (Name × SimpExtension)) := do
  let sets := (← simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  return sets ++ #[(`Lean.Meta.NormCast.normCastExt.up, NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, NormCast.normCastExt.squash),
    -- `grind`'s normalizer (`@[grind norm]`, `@[grind unfold]`), which is not a simp attribute either.
    (`Lean.Meta.Grind.normExt, Grind.normExt)]

/-- Whether `n` is an attribute `env`'s imports register: 0 when not, 1 for a simp attribute (a simp set, as
`getSimpExtension?` finds it), 2 for another. -/
def attributeKind (env : Environment) (n : Name) : IO Nat := do
  unless isAttribute env n do return 0
  if (← simpExtensionMapRef.get).contains n then return 1
  return 2

/-- The declaration that registers attribute `n` (its `ref`), when `env`'s imports register it. -/
def attributeRef (env : Environment) (n : Name) : IO (Option Name) :=
  return (getAttributeImpl env n).toOption.map (·.ref)

/-- Whether attribute `n` is applied after the declaration is compiled (`AttributeApplicationTime.afterCompilation`). -/
def attributeAfterCompilation (env : Environment) (n : Name) : IO Bool :=
  return (getAttributeImpl env n).toOption.any (·.applicationTime == .afterCompilation)

/-- `env` after the scope operations `ops` on scoped extension `ext`, in order: `pushScope` (0), `popScope` (1),
`activateScoped ns` (2) or `setDelimitsLocal depth` (3), as Lean's `section`, `namespace`, `end`, `open` and `in`
make them. -/
def scopeOps (env : Environment) (ext : ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)
    (ops : Array (Nat × Name × Nat)) : Environment :=
  ops.foldl (init := env) fun env (op, ns, depth) => match op with
    | 0 => ext.pushScope env
    | 1 => ext.popScope env
    | 2 => ext.activateScoped env ns
    | _ => ext.setDelimitsLocal env depth

/-- The declarations of the `[macro]`, `[command_elab]`, `[term_elab]` or `[tactic]` entries (`table` 0 to 3) for
syntax kind `kind` in `env`, the latest first (`KeyedDeclsAttribute.getEntries`). -/
def keyedDecls (env : Environment) (table : Nat) (kind : Name) : IO (Array Name) := do
  let decls {γ} (attr : KeyedDeclsAttribute γ) :=
    (attr.getEntries env kind).toArray.map (·.declName)
  return match table with
    | 0 => decls macroAttribute
    | 1 => decls Command.commandElabAttribute
    | 2 => decls Term.termElabAttribute
    | _ => decls Tactic.tacticElabAttribute

/-- Run attribute `attrName`'s handler on `decl` with the attribute's syntax `stx` and kind `kind`, as `runCommand` runs a
command (the handler under `withExporting` when `decl` is public, as Lean runs it). Unless `auxPrefix` is anonymous, the
handler names auxiliary declarations with the declaration name generator `auxPrefix`, `auxIdx`, `auxParents` (a
declaration's attributes run under its `withDeclName`). -/
def runAttribute (attrName decl : Name) (stx : Syntax) (kind : AttributeKind) (auxPrefix : Name) (auxIdx : Nat)
    (auxParents : List Nat) (env : Environment) (opts : Options)
    (mainModule currNamespace : Name) (openDecls : List OpenDecl) (nextMacroScope : Nat) (namePrefix : Name)
    (isPublic isMeta isNoncomputable : Bool) :
    IO (Option (Environment × Nat × Option String)) :=
  runCommand (fun _ => do
      let attr ← ofExcept (getAttributeImpl (← getEnv) attrName)
      Command.liftCoreM <| withExporting (isExporting := !isPrivateName decl) do
        unless auxPrefix.isAnonymous do
          setDeclNGen { namePrefix := auxPrefix, idx := auxIdx, parentIdxs := auxParents }
        attr.add decl stx kind)
    stx env opts mainModule currNamespace openDecls nextMacroScope namePrefix isPublic isMeta isNoncomputable

/-- The entries of the current module that extension `ext` exports (its `exportEntriesFn` on `env`'s state). -/
unsafe def moduleEntriesUnsafe (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
    Array EnvExtensionEntry :=
  (ext.exportEntriesFn env (ext.getState env)).private

@[implemented_by moduleEntriesUnsafe]
opaque moduleEntries (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
  Array EnvExtensionEntry

/-- The compilations `env`'s module postponed and has not resumed, each group once (not those of the modules it
imports, which its importers take from those modules). -/
def pendingCompilations (env : Environment) : Array Compiler.LCNF.PostponedCompileDecls := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for (_, e) in Compiler.LCNF.postponedCompileDeclsExt.getState env do
    if !e.declNames.any seen.contains && e.declNames.all (env.getModuleIdxFor? · |>.isNone) then
      seen := e.declNames.foldl (·.insert ·) seen
      out := out.push e
  return out

/-- The entries extension `ext` exports from `env`'s state at the exported and at the private level (its
`exportEntriesFn`: what `.olean` and `.olean.private` store). The postponed compilations a module exports are the
ones still pending, which its importers resume when they need them. -/
unsafe def exportEntriesUnsafe (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
    Array EnvExtensionEntry × Array EnvExtensionEntry :=
  if ext.name == Compiler.LCNF.postponedCompileDeclsExt.name then
    (#[], (pendingCompilations env).map unsafeCast)
  else
    let oe := ext.exportEntriesFn env (ext.getState env)
    (oe.exported, oe.private)

unsafe def eqnsEntryUnsafe (e : EnvExtensionEntry) : Name × Array Name := unsafeCast e

/-- An entry of Mathlib's `eqnsAttribute` (a declaration and its equation theorems). -/
@[implemented_by eqnsEntryUnsafe]
opaque eqnsEntry (e : EnvExtensionEntry) : Name × Array Name

/-- The entries `env` adds beyond `env₀` to the current module's entries of the persistent extension named `n`. -/
def newModuleEntries (env₀ env : Environment) (n : Name) : IO (Array EnvExtensionEntry) := do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == n) | return #[]
  let es := moduleEntries env ext
  return es.extract (moduleEntries env₀ ext).size es.size

/-- The name of `grind`'s private `symbolPrioExt` (in `Lean.Meta.Tactic.Grind.EMatchTheorem`). -/
def grindSymbolPrioExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
    (Name.mkStr .anonymous "_private") "Lean") "Meta") "Tactic") "Grind") "EMatchTheorem") 0) "Lean") "Meta") "Grind") "symbolPrioExt"

unsafe def grindSymbolPrioUnsafe (e : EnvExtensionEntry) : Json × Name × Nat :=
  let e : ScopedEnvExtension.Entry Grind.SymbolPriorityEntry := unsafeCast e
  let (scope, e) := scopeOf e
  (scope, e.declName, e.prio)

/-- An entry of `grind`'s `symbolPrioExt` (`@[grind symbol]`): its scope, declaration and priority. -/
@[implemented_by grindSymbolPrioUnsafe]
opaque grindSymbolPrio (e : EnvExtensionEntry) : Json × Name × Nat

def binderInfoToString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- A universe level of a `grind` record. -/
partial def levelJson : Level → Json
  | .zero => "zero"
  | .succ l => Json.mkObj [("succ", levelJson l)]
  | .max a b => Json.mkObj [("max", Json.arr #[levelJson a, levelJson b])]
  | .imax a b => Json.mkObj [("imax", Json.arr #[levelJson a, levelJson b])]
  | .param n => Json.mkObj [("param", nameToJson n)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

/-- A term of a `grind` record: bound variables as indices, no binder names, metadata keys and primitive value types retained. -/
partial def exprJson : Expr → Json
  | .bvar i => Json.mkObj [("bvar", i)]
  | .sort u => Json.mkObj [("sort", levelJson u)]
  | .const n us => Json.mkObj [("const", nameToJson n), ("us", Json.arr (us.toArray.map levelJson))]
  | .app f a => Json.mkObj [("app", Json.arr #[exprJson f, exprJson a])]
  | .lam _ t b bi => Json.mkObj [("lam", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .forallE _ t b bi => Json.mkObj [("forallE", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .letE _ t v b _ => Json.mkObj [("letE", Json.arr #[exprJson t, exprJson v, exprJson b])]
  | .lit (.natVal k) => Json.mkObj [("natVal", toString k)]
  | .lit (.strVal s) => Json.mkObj [("strVal", s)]
  | .mdata d e =>
    let data := d.entries.toArray.map fun (k, v) =>
      let v := match v with
        | .ofString s => Json.mkObj [("string", toJson s)]
        | .ofBool b => Json.mkObj [("bool", toJson b)]
        | .ofName n => Json.mkObj [("name", nameToJson n)]
        | .ofNat n => Json.mkObj [("nat", toJson (toString n))]
        | .ofInt n => Json.mkObj [("int", toJson (toString n))]
        | .ofSyntax _ => Json.mkObj [("syntax", Json.null)]
      Json.arr #[nameToJson k, v]
    Json.mkObj [("mdata", exprJson e), ("data", Json.arr data)]
  | .proj s i e => Json.mkObj [("proj", Json.arr #[nameToJson s, i, exprJson e])]
  | .fvar _ => Json.mkObj [("fvar", Json.null)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

def headJson : HeadIndex → Json
  | .const n => Json.mkObj [("const", nameToJson n)]
  | .proj s i => Json.mkObj [("proj", Json.arr #[nameToJson s, i])]
  | .lit (.natVal k) => Json.mkObj [("lit", toString k)]
  | .lit (.strVal s) => Json.mkObj [("lit", s)]
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort => "sort"
  | .lam => "lam"
  | .forallE => "forallE"

/-- The constant a theorem's proof is, as the simp records write it. -/
def proofConst : Expr → Json
  | .const p _ => nameToJson p
  | _ => Json.null

def originDecl : Meta.Grind.Origin → Json
  | .decl n => nameToJson n
  | _ => Json.null

def cnstrJson : Meta.Grind.EMatchTheoremConstraint → Json
  | .notDefEq lhs rhs => Json.mkObj [("notDefEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .defEq lhs rhs => Json.mkObj [("defEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .sizeLt lhs n => Json.mkObj [("sizeLt", Json.arr #[lhs, n])]
  | .depthLt lhs n => Json.mkObj [("depthLt", Json.arr #[lhs, n])]
  | .genLt n => Json.mkObj [("genLt", n)]
  | .isGround i => Json.mkObj [("isGround", i)]
  | .isValue i strict => Json.mkObj [("isValue", Json.arr #[i, toJson strict])]
  | .notValue i strict => Json.mkObj [("notValue", Json.arr #[i, toJson strict])]
  | .maxInsts n => Json.mkObj [("maxInsts", n)]
  | .guard e => Json.mkObj [("guard", exprJson e)]
  | .check e => Json.mkObj [("check", exprJson e)]

/-- The record of an entry of the extension of `grind` attribute `attr`, as `TermElab.emitGrindEntries` writes it. -/
def grindRecord (attr : Name) (scope : Json) : Grind.Entry → String
  | .cases n eager => record [("grind", nameToJson attr), ("cases", nameToJson n), ("eager", toJson eager), ("scope", scope)]
  | .ext n => record [("grind", nameToJson attr), ("ext", nameToJson n), ("scope", scope)]
  | .funCC n => record [("grind", nameToJson attr), ("funCC", nameToJson n), ("scope", scope)]
  | .inj t => record [("grind", nameToJson attr), ("inj", originDecl t.origin), ("proof", proofConst t.proof),
      ("symbols", Json.arr (t.symbols.toArray.map headJson)), ("levelParams", Json.arr (t.levelParams.map nameToJson)),
      ("scope", scope)]
  | .ematch t => record [("grind", nameToJson attr), ("ematch", originDecl t.origin), ("proof", proofConst t.proof), ("kind", t.kind.toAttributeCore),
      ("minIndexable", toJson t.minIndexable), ("numParams", t.numParams),
      ("patterns", Json.arr (t.patterns.toArray.map exprJson)), ("symbols", Json.arr (t.symbols.toArray.map headJson)),
      ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("cnstrs", Json.arr (t.cnstrs.toArray.map cnstrJson)),
      ("scope", scope)]

/-- The `grind` attributes' extensions (`grind`, `lia`, and those registered with `register_grind_attr`), in
attribute name order. -/
def grindExtensions : IO (Array (Name × Grind.Extension)) :=
  return (← Grind.extensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)

/-! Records back into entries: the engine's records of the build's own modules, decoded as the extension entries
`TermElab.lean meta` wrote them from, for the meta layer's states of those extensions. -/

def nameOfJson (j : Json) : Except String Name := do
  let parts ← j.getArr?
  parts.foldlM (init := .anonymous) fun n p =>
    match p with
    | .str s => pure (.str n s)
    | .num _ => do pure (.num n (← p.getNat?))
    | _ => throw s!"a name component {p}"

partial def levelOfJson (j : Json) : Except String Level := do
  if j == "zero" then return .zero
  if let .ok l := j.getObjVal? "succ" then return .succ (← levelOfJson l)
  if let .ok ls := j.getObjVal? "max" then
    let ls ← ls.getArr?
    return .max (← levelOfJson ls[0]!) (← levelOfJson ls[1]!)
  if let .ok ls := j.getObjVal? "imax" then
    let ls ← ls.getArr?
    return .imax (← levelOfJson ls[0]!) (← levelOfJson ls[1]!)
  if let .ok n := j.getObjVal? "param" then return .param (← nameOfJson n)
  throw s!"a level {j}"

def binderInfoOfString : String → Except String BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | s => throw s!"a binder info {s}"

/-- A term of a `grind` record (`exprJson`), binders named `x`. -/
partial def exprOfJson (j : Json) : Except String Expr := do
  let arr (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?
  if let .ok i := j.getObjValAs? Nat "bvar" then return .bvar i
  if let .ok l := j.getObjVal? "sort" then return .sort (← levelOfJson l)
  if let .ok n := j.getObjVal? "const" then
    return .const (← nameOfJson n) (← (← arr "us").toList.mapM levelOfJson)
  if let .ok a := arr "app" then return .app (← exprOfJson a[0]!) (← exprOfJson a[1]!)
  if let .ok a := arr "lam" then
    return .lam `x (← exprOfJson a[0]!) (← exprOfJson a[1]!) (← binderInfoOfString (← a[2]!.getStr?))
  if let .ok a := arr "forallE" then
    return .forallE `x (← exprOfJson a[0]!) (← exprOfJson a[1]!) (← binderInfoOfString (← a[2]!.getStr?))
  if let .ok a := arr "letE" then return .letE `x (← exprOfJson a[0]!) (← exprOfJson a[1]!) (← exprOfJson a[2]!) false
  if let .ok k := j.getObjValAs? String "natVal" then
    if let some k := k.toNat? then return .lit (.natVal k)
  if let .ok s := j.getObjValAs? String "strVal" then return .lit (.strVal s)
  if let .ok e := j.getObjVal? "mdata" then
    -- Retained stock snapshots without `data` contain only the annotation body.
    let mut data : KVMap := {}
    if let .ok es := j.getObjVal? "data" then
      for entry in ← es.getArr? do
        let a ← entry.getArr?
        unless a.size == 2 do throw "a metadata key/value pair"
        let key ← nameOfJson a[0]!
        let v := a[1]!
        let value ←
          if let .ok s := v.getObjValAs? String "string" then pure (DataValue.ofString s)
          else if let .ok b := v.getObjValAs? Bool "bool" then pure (.ofBool b)
          else if let .ok n := v.getObjVal? "name" then pure (.ofName (← nameOfJson n))
          else if let .ok s := v.getObjValAs? String "nat" then
            match s.toNat? with
            | some n => pure (.ofNat n)
            | none => throw "a natural metadata value"
          else if let .ok s := v.getObjValAs? String "int" then
            match s.toInt? with
            | some n => pure (.ofInt n)
            | none => throw "an integer metadata value"
          else throw s!"an unsupported metadata value {v.compress}"
        data := data.insert key value
    return .mdata data (← exprOfJson e)
  if let .ok a := arr "proj" then return .proj (← nameOfJson a[0]!) (← a[1]!.getNat?) (← exprOfJson a[2]!)
  throw s!"a term {j.compress}"

def headOfJson (j : Json) : Except String HeadIndex := do
  if let .ok n := j.getObjVal? "const" then return .const (← nameOfJson n)
  if let .ok a := j.getObjVal? "proj" then
    let a ← a.getArr?
    return .proj (← nameOfJson a[0]!) (← a[1]!.getNat?)
  match j with
  | "sort" => pure .sort
  | "lam" => pure .lam
  | "forallE" => pure .forallE
  | _ => throw s!"a head symbol {j.compress}"

def ematchKindOfString : String → Except String Grind.EMatchTheoremKind
  | "= gen" => pure (.eqLhs true)
  | "=" => pure (.eqLhs false)
  | "=_ gen" => pure (.eqRhs true)
  | "=_" => pure (.eqRhs false)
  | "_=_" => pure (.eqBoth false)
  | "_=_ gen" => pure (.eqBoth true)
  | "←=" => pure .eqBwd
  | "→" => pure .fwd
  | "←" => pure (.bwd false)
  | "← gen" => pure (.bwd true)
  | "=>" => pure .leftRight
  | "<=" => pure .rightLeft
  | "." => pure (.default false)
  | ". gen" => pure (.default true)
  | "" => pure .user
  | s => throw s!"an E-matching theorem kind {s}"

def cnstrOfJson (j : Json) : Except String Grind.EMatchTheoremConstraint := do
  let rhsOf (rhs : Json) : Except String Grind.CnstrRHS := do
    return { levelNames := ← (← (← rhs.getObjVal? "levelNames").getArr?).mapM nameOfJson
             numMVars := ← rhs.getObjValAs? Nat "numMVars"
             expr := ← exprOfJson (← rhs.getObjVal? "expr") }
  let pair (k : String) : Except String (Json × Json) := do
    let a ← (← j.getObjVal? k).getArr?
    return (a[0]!, a[1]!)
  if let .ok _ := j.getObjVal? "notDefEq" then
    let (l, r) ← pair "notDefEq"; return .notDefEq (← l.getNat?) (← rhsOf r)
  if let .ok _ := j.getObjVal? "defEq" then
    let (l, r) ← pair "defEq"; return .defEq (← l.getNat?) (← rhsOf r)
  if let .ok _ := j.getObjVal? "sizeLt" then
    let (l, n) ← pair "sizeLt"; return .sizeLt (← l.getNat?) (← n.getNat?)
  if let .ok _ := j.getObjVal? "depthLt" then
    let (l, n) ← pair "depthLt"; return .depthLt (← l.getNat?) (← n.getNat?)
  if let .ok n := j.getObjVal? "genLt" then return .genLt (← n.getNat?)
  if let .ok i := j.getObjVal? "isGround" then return .isGround (← i.getNat?)
  if let .ok _ := j.getObjVal? "isValue" then
    let (i, s) ← pair "isValue"; return .isValue (← i.getNat?) (← s.getBool?)
  if let .ok _ := j.getObjVal? "notValue" then
    let (i, s) ← pair "notValue"; return .notValue (← i.getNat?) (← s.getBool?)
  if let .ok n := j.getObjVal? "maxInsts" then return .maxInsts (← n.getNat?)
  if let .ok e := j.getObjVal? "guard" then return .guard (← exprOfJson e)
  if let .ok e := j.getObjVal? "check" then return .check (← exprOfJson e)
  throw s!"a grind constraint {j.compress}"

/-- The proof a record names: the constant at its universe parameters. -/
def proofOfJson (env : Environment) (j : Json) : Except String Expr := do
  let p ← nameOfJson j
  let some c := env.find? p | throw s!"a record's proof {p} is not in the environment"
  return mkConst p (c.levelParams.map Level.param)

def scopedOf {α} (j : Json) (a : α) : Except String (ScopedEnvExtension.Entry α) := do
  match j.getObjValD "scope" with
  | .null => pure (.global a)
  | ns => pure (.scoped (← nameOfJson ns) a)

def namesOfJson (j : Json) (k : String) : Except String (Array Name) := do
  (← (← j.getObjVal? k).getArr?).mapM nameOfJson

def headsOfJson (j : Json) (k : String) : Except String (List HeadIndex) := do
  return (← (← (← j.getObjVal? k).getArr?).mapM headOfJson).toList

/-- A `grind` record as the entry of its attribute's extension. -/
def grindEntryOfJson (env : Environment) (j : Json) : Except String (ScopedEnvExtension.Entry Grind.Entry) := do
  let name (k : String) := do nameOfJson (← j.getObjVal? k)
  let e : Grind.Entry ← if let .ok n := j.getObjVal? "ematch" then
      pure <| .ematch {
        levelParams := ← namesOfJson j "levelParams"
        proof := ← proofOfJson env (← j.getObjVal? "proof")
        numParams := ← j.getObjValAs? Nat "numParams"
        patterns := (← (← (← j.getObjVal? "patterns").getArr?).mapM exprOfJson).toList
        symbols := ← headsOfJson j "symbols"
        origin := .decl (← nameOfJson n)
        kind := ← ematchKindOfString (← j.getObjValAs? String "kind")
        minIndexable := ← j.getObjValAs? Bool "minIndexable"
        cnstrs := (← (← (← j.getObjVal? "cnstrs").getArr?).mapM cnstrOfJson).toList }
    else if let .ok n := j.getObjVal? "inj" then
      pure <| .inj {
        levelParams := ← namesOfJson j "levelParams"
        proof := ← proofOfJson env (← j.getObjVal? "proof")
        symbols := ← headsOfJson j "symbols"
        origin := .decl (← nameOfJson n) }
    else if j.getObjVal? "cases" |>.isOk then
      pure <| .cases (← name "cases") (← j.getObjValAs? Bool "eager")
    else if j.getObjVal? "ext" |>.isOk then pure <| .ext (← name "ext")
    else if j.getObjVal? "funCC" |>.isOk then pure <| .funCC (← name "funCC")
    else throw s!"a grind record {j.compress}"
  scopedOf j e

/-- A key of a simp record (`keyToString`). -/
def keyOfString (s : String) : Except String DiscrTree.Key := do
  let name (t : String) : Except String Name :=
    match Syntax.decodeNameLit ("`" ++ t) with | some n => pure n | none => throw s!"a key's name {t}"
  let nat (t : String) : Except String Nat :=
    match t.toNat? with | some k => pure k | none => throw s!"a key's number {t}"
  match s with
  | "*" => pure .star
  | "other" => pure .other
  | "arrow" => pure .arrow
  | _ =>
    if s.startsWith "const:" then
      let ps := (s.drop 6).toString.splitOn ":"
      return .const (← name (":".intercalate ps.dropLast)) (← nat ps.getLast!)
    else if s.startsWith "proj:" then
      let ps := (s.drop 5).toString.splitOn ":"
      let n := ps.length
      return .proj (← name (":".intercalate (ps.take (n - 2)))) (← nat ps[n - 2]!) (← nat ps[n - 1]!)
    else if s.startsWith "lit:\"" then
      match Syntax.decodeStrLit (s.drop 4).toString with
      | some v => pure (.lit (.strVal v))
      | none => throw s!"a key {s}"
    else if s.startsWith "lit:" then
      return .lit (.natVal (← nat (s.drop 4).toString))
    else throw s!"a key {s}"

/-- A `simp` record as the entry of its simp set's extension. -/
def simpEntryOfJson (env : Environment) (j : Json) : Except String (ScopedEnvExtension.Entry SimpEntry) := do
  let e : SimpEntry ← if let .ok n := j.getObjVal? "unfold" then pure (.toUnfold (← nameOfJson n))
    else if let .ok n := j.getObjVal? "unfoldThms" then pure (.toUnfoldThms (← nameOfJson n) (← namesOfJson j "thms"))
    else
      let post ← j.getObjValAs? Bool "post"
      pure <| .thm {
        keys := ← (← (← j.getObjVal? "keys").getArr?).mapM fun k => do keyOfString (← k.getStr?)
        levelParams := ← namesOfJson j "levelParams"
        proof := ← proofOfJson env (← j.getObjVal? "proof")
        priority := ← j.getObjValAs? Nat "priority"
        post
        perm := ← j.getObjValAs? Bool "perm"
        origin := .decl (← nameOfJson (← j.getObjVal? "thm")) post (← j.getObjValAs? Bool "inv")
        rfl := ← j.getObjValAs? Bool "rfl" }
  scopedOf j e

/-- The argument kinds of a generated congruence theorem. -/
def congrKindToString : CongrArgKind → String
  | .fixed => "fixed"
  | .fixedNoParam => "fixedNoParam"
  | .eq => "eq"
  | .cast => "cast"
  | .heq => "heq"
  | .subsingletonInst => "subsingletonInst"

def congrKindOfString : String → Except String CongrArgKind
  | "fixed" => pure .fixed
  | "fixedNoParam" => pure .fixedNoParam
  | "eq" => pure .eq
  | "cast" => pure .cast
  | "heq" => pure .heq
  | "subsingletonInst" => pure .subsingletonInst
  | s => throw s!"a congruence argument kind {s}"

def congrKindsRecord (n : Name) (kinds : Array CongrArgKind) : String :=
  record [("congrKinds", nameToJson n), ("kinds", toJson (kinds.map congrKindToString))]

def funIndParamToString : FunIndParamKind → String
  | .dropped => "dropped"
  | .param => "param"
  | .target => "target"

def funIndParamOfString : String → Except String FunIndParamKind
  | "dropped" => pure .dropped
  | "param" => pure .param
  | "target" => pure .target
  | s => throw s!"a functional induction parameter kind {s}"

def funIndInfoRecord (v : FunIndInfo) : String :=
  record [("funIndInfo", nameToJson v.funIndName), ("funName", nameToJson v.funName),
    ("levelMask", toJson v.levelMask), ("params", toJson (v.params.map funIndParamToString))]

/-- The name of Lean's private `structureExt` (in `Lean.Structure`). -/
def structureExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Structure") 0)
    "Lean") "structureExt"

/-- A `structure` record (`TermElab.lean meta`'s) as the `StructureInfo` of `n`; an auto-parameter as its tactic's
syntax, the value of its `_autoParam` declaration in `env`. -/
def structureInfoOfJson (env : Environment) (n : Name) (j : Json) : Except String StructureInfo := do
  let optName (o : Json) (k : String) : Except String (Option Name) :=
    match o.getObjValD k with
    | .null => pure none
    | v => some <$> nameOfJson v
  let fieldNames ← (← (← j.getObjVal? "fieldNames").getArr?).mapM nameOfJson
  let fields ← (← (← j.getObjVal? "fields").getArr?).mapM fun f => do
    let autoParam? := (← optName f "autoParam").bind fun a => (env.find? a).bind (·.value?)
    pure ({ fieldName := ← nameOfJson (← f.getObjVal? "name"), projFn := ← nameOfJson (← f.getObjVal? "projFn"),
            subobject? := ← optName f "subobject", binderInfo := ← binderInfoOfString (← f.getObjValAs? String "binderInfo"),
            autoParam? } : StructureFieldInfo)
  let parents ← (← (← j.getObjVal? "parents").getArr?).mapM fun p => do
    pure ({ structName := ← nameOfJson (← p.getObjVal? "structName"), subobject := ← p.getObjValAs? Bool "subobject",
            projFn := ← nameOfJson (← p.getObjVal? "projFn") } : StructureParentInfo)
  return { structName := n, fieldNames, fieldInfo := fields.qsort StructureFieldInfo.lt, parentInfo := parents }

/-- A `matcher` record (`TermElab.lean meta`'s) as its `MatcherInfo`; `overlaps` lists each alternative with the
alternatives that may overlap it. -/
def matcherInfoOfJson (j : Json) : Except String Meta.MatcherInfo := do
  let altInfos ← (← (← j.getObjVal? "altInfos").getArr?).mapM fun a => do
    pure ({ numFields := ← a.getObjValAs? Nat "numFields", numOverlaps := ← a.getObjValAs? Nat "numOverlaps",
            hasUnitThunk := ← a.getObjValAs? Bool "hasUnitThunk" } : Meta.Match.AltParamInfo)
  let uElimPos? ← match j.getObjValD "uElimPos" with
    | .null => pure none
    | v => some <$> fromJson? v
  let discrInfos ← (← (← j.getObjVal? "discrInfos").getArr?).mapM fun d => do
    match d.getObjValD "hName" with
    | .null => pure ({} : Meta.Match.DiscrInfo)
    | v => pure { hName? := some (← nameOfJson v) }
  let mut overlaps : Meta.Match.Overlaps := {}
  for o in ← (← j.getObjVal? "overlaps").getArr? do
    let pair ← o.getArr?
    let overlapped ← fromJson? (← pair[0]?.elim (throw "an overlap entry") pure)
    for s in ← (← pair[1]?.elim (throw "an overlap entry") pure).getArr? do
      overlaps := overlaps.insert (← fromJson? s) overlapped
  return { numParams := ← j.getObjValAs? Nat "numParams", numDiscrs := ← j.getObjValAs? Nat "numDiscrs", altInfos,
           uElimPos?, discrInfos, overlaps }

/-- The `MatcherInfo` of a `matcher` record, for a matcher the native elaborator made in the declaration it runs. -/
def matcherInfoOfRecord (record : String) : Option Meta.MatcherInfo :=
  (Json.parse record >>= matcherInfoOfJson).toOption

/-- Lean's `MatchEqns` of the native elaborator's equations of a matcher: their names, the splitter and the splitter's
matcher record. -/
def matchEqnsOf (eqnNames : Array Name) (splitterName : Name) (record : String) : Except String Meta.Match.MatchEqns := do
  return { eqnNames, splitterName, splitterMatchInfo := ← matcherInfoOfJson (← Json.parse record) }

/-- The private extensions that mark sparse `casesOn`s and hold their shape. -/
def sparseCasesOnExtName : Name := Name.mkNum `_private.Lean.AuxRecursor 0 ++ `Lean.sparseCasesOnExt
def metaExtName : Name := Name.mkNum `_private.Lean.Compiler.MetaAttr 0 ++ `Lean.metaExt
def sparseCasesOnInfoExtName : Name :=
  Name.mkNum `_private.Lean.Meta.Constructions.SparseCasesOn 0 ++ `Lean.Meta.sparseCasesOnInfoExt

/-- The extensions whose source records the bridge decodes, each with the kind of its records (their first key). -/
def decodedExtensions : IO (Array (Name × String)) := do
  return (← simpSets).map (·.2.ext.name, "simp") ++ (← grindExtensions).map (·.2.ext.name, "grind") ++
    (← Simp.simprocExtensionMapRef.get).toArray.map (·.2.ext.name, "simproc") ++
    #[(grindSymbolPrioExtName, "grindSymbolPrio"), (congrKindsExt.name, "congrKinds"), (funIndInfoExt.name, "funIndInfo"),
      (reducibilityCoreExt.name, "reducibility"), (reducibilityExtraExt.ext.name, "reducibility"),
      (Ext.extExtension.ext.name, "ext"), (structureExtName, "structure"), (projectionFnInfoExt.name, "projection"),
      (Meta.Match.Extension.extension.name, "matcher"), (auxRecExt.name, "auxRecursor"), (noConfusionExt.name, "noConfusion"),
      (sparseCasesOnExtName, "sparseCasesOn"), (sparseCasesOnExtName, "ctorElim"), (sparseCasesOnInfoExtName, "sparseCasesOn"), (metaExtName, "meta"),
      (noncomputableExt.name, "noncomputable"), (Meta.matcherLikeExt.name, "matcherLike"), (classExtension.name, "class")]

/-- The entries of extension `ext` that the records `recs` (`TermElab.lean meta`'s, of one module) hold, decoded
in `env` (where their proofs' constants are), as the module exports them, or as it adds them when `adding` (a simproc
extension's entries then carry the simproc, `toSimprocEntry`). At the exported level, simp and grind's
`exportEntry?` omit annotations on private declarations, whose constants are only in the module's private part; tag
extensions (`meta`, `noncomputable`, …) and `noConfusionExt` export every entry. -/
unsafe def recordEntriesUnsafe (env : Environment) (ext : Name) (includePrivate adding : Bool)
    (recs : Array String) : IO (Array EnvExtensionEntry) := do
  let mut out := #[]
  let sets ← simpSets
  let grinds ← grindExtensions
  let procs ← Simp.simprocExtensionMapRef.get
  for r in recs do
    let j ← IO.ofExcept (Json.parse r)
    let attr (k : String) := (j.getObjVal? k).toOption.bind (nameOfJson · |>.toOption)
    let exported (keys : List String) : IO Bool := do
      if includePrivate then return true
      for k in keys do
        if let .ok n := j.getObjVal? k then
          return !isPrivateName (← IO.ofExcept (nameOfJson n))
      throw <| IO.userError s!"a record's declaration {j.compress}"
    if let some a := attr "simp" then
      if sets.any (fun (n, e) => n == a && e.ext.name == ext) then
        if ← exported ["unfold", "unfoldThms", "thm"] then
          out := out.push (unsafeCast (← IO.ofExcept (simpEntryOfJson env j)))
    else if let some a := attr "grind" then
      if grinds.any (fun (n, e) => n == a && e.ext.name == ext) then
        if ← exported ["ematch", "inj", "cases", "ext", "funCC"] then
          out := out.push (unsafeCast (← IO.ofExcept (grindEntryOfJson env j)))
    else if let some n := attr "simproc" then
      if procs.toArray.any (fun (a, e) => some a == attr "set" && e.ext.name == ext) then
        if ← exported ["simproc"] then
          let keys ← IO.ofExcept do
            (← (← j.getObjVal? "keys").getArr?).mapM fun k => do keyOfString (← k.getStr?)
          let e : Simp.SimprocOLeanEntry := { declName := n, post := ← IO.ofExcept (j.getObjValAs? Bool "post"), keys }
          if adding then
            out := out.push (unsafeCast (← IO.ofExcept (scopedOf j (← (Simp.toSimprocEntry e).run { env, opts := {} }))))
          else
            out := out.push (unsafeCast (← IO.ofExcept (scopedOf j e)))
    else if let some n := attr "ext" then
      if ext == Ext.extExtension.ext.name then
        if ← exported ["ext"] then
          let keys ← IO.ofExcept do
            (← (← j.getObjVal? "keys").getArr?).mapM fun k => do keyOfString (← k.getStr?)
          let priority ← IO.ofExcept (j.getObjValAs? Nat "priority")
          let thm : Ext.ExtTheorem := { declName := n, keys, priority }
          out := out.push (unsafeCast (← IO.ofExcept (scopedOf j thm)))
    else if let some n := attr "grindSymbolPrio" then
      if ext == grindSymbolPrioExtName then
        let e : Grind.SymbolPriorityEntry := { declName := n, prio := ← IO.ofExcept (j.getObjValAs? Nat "prio") }
        out := out.push (unsafeCast (← IO.ofExcept (scopedOf j e)))
    else if let some n := attr "reducibility" then
      if (ext == reducibilityCoreExt.name || ext == reducibilityExtraExt.ext.name) && env.contains n then
        let status ← IO.ofExcept (reducibilityOfString (← IO.ofExcept (j.getObjValAs? String "status")))
        let core := j.getObjValD "scope" == Json.null && (env.getModuleIdxFor? n).isNone
        if ext == reducibilityCoreExt.name && core then
          out := out.push (unsafeCast (n, status))
        else if ext == reducibilityExtraExt.ext.name && !core then
          out := out.push (unsafeCast (← IO.ofExcept (scopedOf j (n, status))))
    else if let some n := attr "meta" then
      if ext == metaExtName then
        out := out.push (unsafeCast n)
    else if let some n := attr "noncomputable" then
      if ext == noncomputableExt.name then
        out := out.push (unsafeCast n)
    else if let some n := attr "auxRecursor" then
      if ext == auxRecExt.name then
        out := out.push (unsafeCast n)
    else if let some n := attr "ctorElim" then
      if ext == sparseCasesOnExtName then
        out := out.push (unsafeCast n)
    else if let some n := attr "matcherLike" then
      if ext == Meta.matcherLikeExt.name then
        out := out.push (unsafeCast n)
    else if let some n := attr "noConfusion" then
      if ext == noConfusionExt.name then
        let arity ← IO.ofExcept (j.getObjValAs? Nat "arity")
        let info : NoConfusionInfo ← match j.getObjValAs? Nat "fields" with
          | .ok fields => pure (.perCtor arity fields)
          | .error _ => pure (.regular arity (← IO.ofExcept (j.getObjValAs? Nat "lhs")) (← IO.ofExcept (j.getObjValAs? Nat "rhs")))
        out := out.push (unsafeCast (n, info))
    else if let some n := attr "sparseCasesOn" then
      if ← exported ["sparseCasesOn"] then
        if ext == sparseCasesOnExtName then
          out := out.push (unsafeCast n)
        else if ext == sparseCasesOnInfoExtName then
          let ctors ← IO.ofExcept do (← j.getObjValAs? (Array Json) "ctors").mapM nameOfJson
          let info : Meta.SparseCasesOnInfo := {
            indName := ← IO.ofExcept (nameOfJson (← IO.ofExcept (j.getObjVal? "indName")))
            majorPos := ← IO.ofExcept (j.getObjValAs? Nat "majorPos")
            arity := ← IO.ofExcept (j.getObjValAs? Nat "arity")
            insterestingCtors := ctors }
          out := out.push (unsafeCast (n, info))
    else if let some n := attr "congrKinds" then
      if ext == congrKindsExt.name && env.contains n then
        let kinds ← IO.ofExcept do
          (← j.getObjValAs? (Array String) "kinds").mapM congrKindOfString
        out := out.push (unsafeCast (n, kinds))
    else if let some n := attr "funIndInfo" then
      if ext == funIndInfoExt.name && env.contains n then
        let info ← IO.ofExcept do
          pure (⟨← nameOfJson (← j.getObjVal? "funName"), n,
            ← j.getObjValAs? (Array Bool) "levelMask",
            ← (← j.getObjValAs? (Array String) "params").mapM funIndParamOfString⟩ : FunIndInfo)
        out := out.push (unsafeCast (n, info))
    else if let some n := attr "structure" then
      if ext == structureExtName then
        out := out.push (unsafeCast (← IO.ofExcept (structureInfoOfJson env n j)))
    else if let some n := attr "matcher" then
      if ext == Meta.Match.Extension.extension.name then
        if ← exported ["matcher"] then
          let e : Meta.Match.Extension.Entry := { name := n, info := ← IO.ofExcept (matcherInfoOfJson j) }
          out := out.push (unsafeCast e)
    else if let (some n, .ok outParams) := (attr "class", j.getObjValAs? (Array Nat) "outParams") then
      -- `classExtension` exports every entry, a private class's too.
      if ext == classExtension.name then
        let e : ClassEntry := { name := n, outParams, outLevelParams := ← IO.ofExcept (j.getObjValAs? (Array Nat) "outLevelParams") }
        out := out.push (unsafeCast e)
    else if let some n := attr "projection" then
      if ext == projectionFnInfoExt.name then
        let p ← IO.ofExcept do
          pure ({ ctorName := ← nameOfJson (← j.getObjVal? "ctor"), numParams := ← j.getObjValAs? Nat "nparams",
                  i := ← j.getObjValAs? Nat "i", fromClass := ← j.getObjValAs? Bool "fromClass" } : ProjectionFunctionInfo)
        out := out.push (unsafeCast (n, p))
  -- Imported entries are looked up by binary search, in the order Lean exports them.
  if ext == structureExtName then
    return ((out.map (unsafeCast · : EnvExtensionEntry → StructureInfo)).qsort StructureInfo.lt).map unsafeCast
  if ext == projectionFnInfoExt.name then
    return ((out.map (unsafeCast · : EnvExtensionEntry → Name × ProjectionFunctionInfo)).qsort
      (fun a b => Name.quickLt a.1 b.1)).map unsafeCast
  -- Tag and map declaration extensions export their entries sorted (`binSearch` finds them by `Name.quickLt`).
  if [auxRecExt.name, sparseCasesOnExtName, metaExtName, noncomputableExt.name, Meta.matcherLikeExt.name].contains ext then
    return ((out.map fun e => (unsafeCast e : Name)).qsort Name.quickLt).map unsafeCast
  if [noConfusionExt.name, sparseCasesOnInfoExtName].contains ext then
    return ((out.map fun e => (unsafeCast e : Name × Unit)).qsort (fun a b => Name.quickLt a.1 b.1)).map unsafeCast
  return out


/-- The name of Lean's private `namespacesExt`. -/
def namespacesExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Namespace") 0) "Lean") "namespacesExt"

/-- The names of the extensions `newRecords` takes records from. -/
def recordExtensions : IO (Array Name) := do
  let procs := (← Simp.simprocExtensionMapRef.get).toArray
  return (← simpSets).map (·.2.ext.name) ++ procs.map (·.2.ext.name) ++
    #[instanceExtension.ext.name, reducibilityExtraExt.ext.name, reducibilityCoreExt.name, protectedExt.name,
      namespacesExtName, `eqnsAttribute, grindSymbolPrioExtName, congrKindsExt.name, funIndInfoExt.name, metaExtName,
      noncomputableExt.name] ++
      (← grindExtensions).map (·.2.ext.name)

/-- The declarations the tag extension named `ext` tags in `env` (`TagDeclarationExtension`'s state). -/
unsafe def tagStateUnsafe (ext : Name) (env : Environment) : IO NameSet := do
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name == ext) | throw <| IO.userError s!"no extension {ext}"
  let e : SimplePersistentEnvExtension Name NameSet := unsafeCast e
  return e.getState env

@[implemented_by tagStateUnsafe]
opaque tagState (ext : Name) (env : Environment) : IO NameSet

/-- The records of what `env` adds beyond `env₀` to the extensions named `changed`. -/
def newRecords (env₀ env : Environment) (changed : Array Name) : IO (Array String) := do
  let mut out := #[]
  for (attr, ext) in ← simpSets do
    unless changed.contains ext.ext.name do continue
    for e in newEntries ext env₀ env do
      let (scope, e) := scopeOf e
      match e with
      | .thm t =>
        let (n, inv) := match t.origin with
          | .decl n _ inv => (nameToJson n, inv)
          | _ => (Json.null, false)
        let proof := match t.proof with
          | .const p _ => nameToJson p
          | _ => Json.null
        out := out.push <| record [("simp", nameToJson attr), ("thm", n), ("proof", proof),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
          ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
          ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]
      | .toUnfold n => out := out.push <| record [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
      | .toUnfoldThms n thms =>
        out := out.push <| record [("simp", nameToJson attr), ("unfoldThms", nameToJson n),
          ("thms", Json.arr (thms.map nameToJson)), ("scope", scope)]
  for (attr, ext) in (← Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1) do
    unless changed.contains ext.ext.name do continue
    for e in newEntries ext env₀ env do
      let (scope, e) := scopeOf e
      out := out.push <| record [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  if changed.contains instanceExtension.ext.name then
    for e in newEntries instanceExtension env₀ env do
      let (scope, e) := scopeOf e
      let some n := e.globalName? | continue
      let cls := match (e.keys[0]? : Option DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
      out := out.push <| record [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
        ("synthOrder", toJson e.synthOrder), ("scope", scope), ("keys", toJson (e.keys.map keyToString))]
  if changed.contains Term.termElabAttribute.ext.ext.name then
    for e in newEntries Term.termElabAttribute.ext env₀ env do
      let (scope, e) := scopeOf e
      out := out.push <| record [("termElab", nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)]
  if changed.contains reducibilityExtraExt.ext.name then
    for e in newEntries reducibilityExtraExt env₀ env do
      let (scope, (n, status)) := scopeOf e
      out := out.push <| record [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)]
  if changed.contains reducibilityCoreExt.name then
    let old := reducibilityCoreExt.getState env₀
    for (n, status) in (reducibilityCoreExt.getState env).toList do
      if old.find? n != some status then
        out := out.push <| record [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", Json.null)]
  if changed.contains `eqnsAttribute then
    if let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == `eqnsAttribute) then
      for e in moduleEntries env ext do
        let (n, thms) := eqnsEntry e
        out := out.push <| record [("eqns", nameToJson n), ("thms", Json.arr (thms.map nameToJson))]
  for (attr, ext) in ← grindExtensions do
    unless changed.contains ext.ext.name do continue
    for e in newEntries ext env₀ env do
      let (scope, e) := scopeOf e
      out := out.push (grindRecord attr scope e)
  if changed.contains grindSymbolPrioExtName then
    for e in ← newModuleEntries env₀ env grindSymbolPrioExtName do
      let (scope, n, prio) := grindSymbolPrio e
      out := out.push <| record [("grindSymbolPrio", nameToJson n), ("prio", prio), ("scope", scope)]
  if changed.contains namespacesExtName then
    for n in env.getNamespaces do
      unless env₀.isNamespace n do
        out := out.push <| record [("namespace", nameToJson n)]
  if changed.contains protectedExt.name then
    let old := protectedExt.getState env₀
    for n in (protectedExt.getState env).toList do
      unless old.contains n do
        out := out.push <| record [("protected", nameToJson n)]
  if changed.contains congrKindsExt.name then
    let old := congrKindsExt.getState env₀
    for (n, kinds) in (congrKindsExt.getState env).toList do
      unless old.find? n == some kinds do
        out := out.push (congrKindsRecord n kinds)
  if changed.contains funIndInfoExt.name then
    let old := funIndInfoExt.getState env₀
    for (n, info) in (funIndInfoExt.getState env).toList do
      unless (old.find? n).map funIndInfoRecord == some (funIndInfoRecord info) do
        out := out.push (funIndInfoRecord info)
  for (ext, key) in [(metaExtName, "meta"), (noncomputableExt.name, "noncomputable")] do
    if changed.contains ext then
      let old ← tagState ext env₀
      for n in (← tagState ext env).toList do
        unless old.contains n do
          out := out.push <| record [(key, nameToJson n)]
  return out

/-- This file's text as it was built, which the meta layer checks against the text it was compiled with. -/
def sourceText : String := include_str "LeapMeta.lean"

/-! Code generation: Lean's compiler on the build's own declarations, and the IR the interpreter runs. -/

/-- Lean's deriving handlers for class `className` on the types `typeNames` (`applyDerivingHandlers`), as a command:
those of a class without a native port, a project's own among them. -/
def derivingCommand (className : Name) (typeNames : Array Name) : Command.CommandElab := fun _ =>
  Lean.Elab.applyDerivingHandlers className typeNames

/-- Lean's delta deriving for the definition `declName` (`elabMutualDef`'s `processDeriving`): each class of its
`deriving` clause (`classes`, `derivingClass` syntax), as a command. -/
def defDerivingCommand (declName : Name) (classes : Array Syntax) : Command.CommandElab := fun _ =>
  Command.liftTermElabM do
    for classStx in classes do
      let view ← DerivingClassView.ofSyntax ⟨classStx⟩
      withRef classStx <| withLogging <| withLCtx {} {} do
        let info ← withoutExporting <| getConstInfo declName
        lambdaTelescope info.value! fun xs _ => do
          let decl := mkAppN (.const declName (info.levelParams.map mkLevelParam)) xs
          Term.processDefDeriving view decl

/-- The inline attributes `inlines` (`setInlineAttribute`, kinds numbered as `InlineAttributeKind`) and the
implementations `impls` (`setImplementedBy`), then Lean's `compileDecls` on each group of `groups` in turn, as a
command (run by `runCommand`): a group in a `noncomputable section` logs no error unless one of its definitions is
`meta` (`PreDefinition.compileDecl`). -/
def compileCommand (inlines : Array (Name × Nat)) (impls : Array (Name × Name)) (groups : Array (Array Name × Bool))
    (postpone : Bool) : Command.CommandElab := fun _ =>
  Command.liftCoreM do
    for (n, k) in inlines do
      let kind : Compiler.InlineAttributeKind := match k with
        | 0 => .inline | 1 => .noinline | 2 => .macroInline | 3 => .inlineIfReduce | _ => .alwaysInline
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) n kind))
    for (n, i) in impls do
      Lean.setImplementedBy n i
    -- With `postpone`, Lean's checks run now and code is generated when something needs it
    -- (`compiler.postponeCompile`): `meta` definitions at once, others when a compilation that runs code reaches them
    -- (`resumeCompilation`). A module whose code other modules run at compile time is compiled at once.
    withOptions (Compiler.compiler.postponeCompile.set · postpone) do
      for (names, noncomputableSection) in groups do
        compileDecls names (logErrors := !noncomputableSection || names.any (isMarkedMeta (← getEnv)))

/-- Lean's parser extension takes up the entries a command of the native elaborator registered (`scope`: 0 global, 1
scoped to `ns`, 2 local), as `addSyntaxNodeKind`, `addToken`, `addParserCategory` and the parser attributes add them;
a parser is made of its declaration (`mkParserOfConstant`). -/
def parserEntriesCommand (entries : Array (Nat × Name × Parser.ParserExtension.OLeanEntry)) : Command.CommandElab := fun _ => do
  for (scope, ns, e) in entries do
    let entry : Parser.ParserExtension.Entry ← match e with
      | .token tk => pure (.token tk)
      | .kind k => pure (.kind k)
      | .category c d b => pure (.category c d b)
      | .parser cat d prio => do
        let categories := (Parser.parserExtension.getState (← getEnv)).categories
        let (leading, p) ← ((Parser.mkParserOfConstant categories d).run { env := ← getEnv, opts := ← getOptions } : IO _)
        pure (.parser cat d leading p prio)
    modifyEnv fun env => match scope with
      | 0 => Parser.parserExtension.addEntry env entry
      | 1 => Parser.parserExtension.addScopedEntry env ns entry
      | _ => Parser.parserExtension.addLocalEntry env entry

/-- The `[init]` declarations the build's process has run. -/
initialize ranInits : IO.Ref NameSet ← IO.mkRef {}

/-- The module's `[init]` declarations and their initializers, which every importer runs, compiled before the module
ends: their postponed compilations resumed. -/
def resumeInitsCommand : Command.CommandElab := fun _ => Command.liftCoreM do
  let opts ← getOptions
  let inits := (regularInitAttr.ext.getState (← getEnv)).2.foldl (init := #[]) fun acc decl initDecl => acc.push (decl, initDecl)
  for (decl, initDecl) in inits do
    for n in [decl, initDecl] do
      if (Compiler.LCNF.postponedCompileDeclsExt.getState (← getEnv)).contains n then
        Compiler.LCNF.resumeCompilation n opts

/-- Lean's `runInitAttrForMod` for a module of the build that `env` imports as `mod` (at `modIdx`), in the build's one
process: each `[init]` declaration at most once (`interpretedModInits`, per declaration since each module's importers
reach it with their own phases), when the import's IR phases run it. -/
unsafe def runModuleInits (env : Environment) (opts : Options) (mod : EffectiveImport) (modIdx : Nat) : IO Unit := do
  let initRuntime := mod.irPhases != .runtime
  let modEntries := regularInitAttr.ext.getModuleEntries env modIdx
  let modEntries := modEntries ++ (regularInitAttr.ext.getModuleIREntries env modIdx).filter (!modEntries.contains ·)
  for (decl, initDecl) in modEntries do
    if !initRuntime && getIRPhases env decl == .runtime then continue
    if (← ranInits.get).contains decl then continue
    ranInits.modify (·.insert decl)
    if initDecl.isAnonymous then
      let initFn ← IO.ofExcept <| env.evalConst (checkMeta := false) (IO Unit) opts decl
      initFn
    else
      runInit env opts decl initDecl


/-- The IR declaration of `n` in `env`, as Lean's interpreter finds it. -/
def findIRDecl (env : Environment) (n : Name) : Option IR.Decl :=
  IR.findEnvDecl env n

/-- The functions the IR declaration `n` of `env` calls (`IR.collectUsedDecls`), none without one. -/
def irUses (env : Environment) (n : Name) : Array Name :=
  match IR.findEnvDecl env n with
  | some d => IR.collectUsedDecls env [d]
  | none => #[]

def emptyRealizationContexts (_ : Unit) : NameMap NonScalar := {}

def realizationContext? (m : NameMap α) (n : Name) : Option α := m.find? n

def insertRealizationContext (m : NameMap α) (n : Name) (ctx : α) : NameMap α := m.insert n ctx

/-- The option values used by native primitives in a realization's fresh meta state. -/
def realizationNativeOptions (opts : Options) : Array String := #[
  toString (backward.isDefEq.respectTransparency.get opts),
  toString (backward.isDefEq.respectTransparency.types.get opts),
  toString (maxSynthPendingDepth.get opts), toString (autoImplicit.get opts),
  toString (relaxedAutoImplicit.get opts), toString (Elab.Term.«match».ignoreUnusedAlts.get opts),
  toString (Elab.async.get opts), toString (maxHeartbeats.get opts),
  toString (synthInstance.maxHeartbeats.get opts)]

/-- Run a realization callback with the native state belonging to its saved environment. -/
@[extern "leap_realize_value_isolated"]
opaque realizeValueIsolated (realize : Environment → Options → BaseIO Dynamic)
    (env : Environment) (opts : Options) : BaseIO Dynamic


/-! The native elaborator's info trees as Lean's `InfoTree`s (`elab/src/elab/lean_meta/info.rs`). -/

def infoNode (i : Elab.Info) (children : Array Elab.InfoTree) : Elab.InfoTree := .node i children.toPArray'

def infoContext (c : Elab.PartialContextInfo) (t : Elab.InfoTree) : Elab.InfoTree := .context c t

def infoHole (m : MVarId) : Elab.InfoTree := .hole m

/-- `flags`: bit 0 `isBinder`, bit 1 `isDisplayableTerm`. -/
def termInfo (elaborator : Name) (stx : Syntax) (lctx : LocalContext) (expectedType? : Option Expr) (expr : Expr)
    (flags : Nat) : Elab.Info :=
  .ofTermInfo { elaborator, stx, lctx, expectedType?, expr, isBinder := flags % 2 == 1, isDisplayableTerm := flags / 2 % 2 == 1 }

def partialTermInfo (elaborator : Name) (stx : Syntax) (lctx : LocalContext) (expectedType? : Option Expr) : Elab.Info :=
  .ofPartialTermInfo { elaborator, stx, lctx, expectedType? }

def commandInfo (elaborator : Name) (stx : Syntax) : Elab.Info := .ofCommandInfo { elaborator, stx }

def tacticInfo (elaborator : Name) (stx : Syntax) (mctxBefore : MetavarContext) (goalsBefore : Array MVarId)
    (mctxAfter : MetavarContext) (goalsAfter : Array MVarId) : Elab.Info :=
  .ofTacticInfo { elaborator, stx, mctxBefore, goalsBefore := goalsBefore.toList, mctxAfter, goalsAfter := goalsAfter.toList }

def macroExpansionInfo (lctx : LocalContext) (stx output : Syntax) : Elab.Info := .ofMacroExpansionInfo { lctx, stx, output }

def fieldInfo (projName fieldName : Name) (lctx : LocalContext) (val : Expr) (stx : Syntax) : Elab.Info :=
  .ofFieldInfo { projName, fieldName, lctx, val, stx }

def fvarAliasInfo (userName : Name) (id baseId : FVarId) : Elab.Info := .ofFVarAliasInfo { userName, id, baseId }

def bodyInfo (stx : Syntax) (value? : Option Expr) : Elab.Info := Term.mkBodyInfo stx value?

/-- The command context of a native elaboration's trees, in the build's file. -/
def commandCtx (env : Environment) (mctx : MetavarContext) (options : Options) (currNamespace : Name)
    (openDecls : List OpenDecl) (namePrefix : Name) : IO Elab.PartialContextInfo := do
  let (_, fileMap) ← fileRef.get
  return .commandCtx { env, fileMap, mctx, options, currNamespace, openDecls, ngen := { namePrefix } }

/-- `s` with the trees `ts` the native elaborator recorded for Lean code running in a declaration added to its info
state. -/
def pushCoreInfoTrees (s : Core.State) (ts : Array Elab.InfoTree) : Core.State :=
  if s.infoState.enabled then
    { s with infoState := { s.infoState with trees := ts.foldl (·.push ·) s.infoState.trees } }
  else s

/-- `s` with the trees `ts` the native elaborator recorded for a command added to its info state. -/
def pushCommandInfoTrees (s : Command.State) (ts : Array Elab.InfoTree) : Command.State :=
  if s.infoState.enabled then
    { s with infoState := { s.infoState with trees := ts.foldl (·.push ·) s.infoState.trees } }
  else s

/-! A tree Lean code recorded, made to outlive the declaration whose engine terms it refers to: its terms
materialized with their metavariables instantiated, its local contexts rebuilt from them, the engine's free variables
and metavariables renamed as the native trees of the same conversion name them (`info.rs`). Outside a conversion these
are the identity. -/

@[noinline] opaque freezeExpr (e : Expr) : Expr := e
@[noinline] opaque freezeFVarId (x : FVarId) : FVarId := x
@[noinline] opaque freezeMVarId (m : MVarId) : MVarId := m
/-- The conversion's metavariable context, standing for `m`. -/
@[noinline] opaque frozenMCtx (m : MetavarContext) : MetavarContext := m
/-- `freezeLCtxCore`, once per local context of a conversion. -/
@[noinline] opaque freezeLCtx (lctx : LocalContext) : LocalContext := lctx

def freezeLCtxCore (lctx : LocalContext) : LocalContext :=
  lctx.foldl (init := {}) fun l d => match d with
    | .cdecl _ x n ty bi k => l.mkLocalDecl (freezeFVarId x) n (freezeExpr ty) bi k
    | .ldecl _ x n ty v nonDep k => l.mkLetDecl (freezeFVarId x) n (freezeExpr ty) (freezeExpr v) nonDep k

def freezeTermInfo (i : Elab.TermInfo) : Elab.TermInfo :=
  { i with lctx := freezeLCtx i.lctx, expectedType? := i.expectedType?.map freezeExpr, expr := freezeExpr i.expr }

def freezeInfo : Elab.Info → Elab.Info
  | .ofTermInfo i => .ofTermInfo (freezeTermInfo i)
  | .ofPartialTermInfo i => .ofPartialTermInfo { i with lctx := freezeLCtx i.lctx, expectedType? := i.expectedType?.map freezeExpr }
  | .ofTacticInfo i => .ofTacticInfo { i with
      mctxBefore := frozenMCtx i.mctxBefore, goalsBefore := i.goalsBefore.map freezeMVarId,
      mctxAfter := frozenMCtx i.mctxAfter, goalsAfter := i.goalsAfter.map freezeMVarId }
  | .ofMacroExpansionInfo i => .ofMacroExpansionInfo { i with lctx := freezeLCtx i.lctx }
  | .ofFieldInfo i => .ofFieldInfo { i with lctx := freezeLCtx i.lctx, val := freezeExpr i.val }
  | .ofCompletionInfo c => .ofCompletionInfo <| match c with
    | .dot ti e? => .dot (freezeTermInfo ti) (e?.map freezeExpr)
    | .id stx id dot lctx e? => .id stx id dot (freezeLCtx lctx) (e?.map freezeExpr)
    | .dotId stx id lctx e? => .dotId stx id (freezeLCtx lctx) (e?.map freezeExpr)
    | .fieldId stx id lctx s => .fieldId stx id (freezeLCtx lctx) s
    | c => c
  | .ofFVarAliasInfo i => .ofFVarAliasInfo { i with id := freezeFVarId i.id, baseId := freezeFVarId i.baseId }
  | .ofCustomInfo i => match i.value.get? Term.BodyInfo with
    | some b => Term.mkBodyInfo i.stx (b.value?.map freezeExpr)
    | none => .ofCustomInfo i
  | .ofDelabTermInfo i => .ofDelabTermInfo { i with toTermInfo := freezeTermInfo i.toTermInfo }
  | i => i

def freezePartialContext : Elab.PartialContextInfo → Elab.PartialContextInfo
  | .commandCtx c => .commandCtx { c with mctx := frozenMCtx c.mctx }
  | .autoImplicitCtx xs => .autoImplicitCtx (xs.map freezeExpr)
  | c => c

partial def freezeInfoTree : Elab.InfoTree → Elab.InfoTree
  | .context c t => .context (freezePartialContext c) (freezeInfoTree t)
  | .node i cs => .node (freezeInfo i) (cs.map freezeInfoTree)
  | .hole m => .hole (freezeMVarId m)

/-- The trees `ts` with their holes filled in: hole `ids[i]` by `vals[i]` (`InfoTree.substitute`). -/
def substituteInfoTrees (ts : Array Elab.InfoTree) (ids : Array MVarId) (vals : Array Elab.InfoTree) : Array Elab.InfoTree :=
  let a : PersistentHashMap MVarId Elab.InfoTree := (ids.zip vals).foldl (fun m (i, t) => m.insert i t) {}
  ts.map (·.substitute a)

/-- Every linter registered: the meta layer runs the initializers of all the build's modules. -/
initialize allLintersRef : IO.Ref (Array Command.Linter) ← IO.mkRef #[]

/-- Lean's linters for elaborating a module whose environment is `env`, as a `lean` process elaborating it has
them: Lean's own (builtin) ones and those its imports declare. -/
def scopeLinters (env : Environment) : IO Unit := do
  let all ← allLintersRef.get
  let all := all ++ (← Command.lintersRef.get).filter fun l => !all.any (·.name == l.name)
  allLintersRef.set all
  -- A private declaration's name has its module: `_private.<module>.0.<name>`.
  let rec privateModule? : Name → Option Name
    | .num p 0 => if p.getRoot == `_private then some (p.replacePrefix `_private .anonymous) else privateModule? p
    | .num p _ | .str p _ => privateModule? p
    | .anonymous => none
  let core (m : Name) := [`Lean, `Init, `Std].contains m.getRoot
  Command.lintersRef.set <| all.filter fun l => match privateModule? l.name with
    | some m => core m || (env.getModuleIdx? m).isSome
    | none => core l.name || env.contains l.name

/-- The stateful linters' states after the latest top-level command (`Command.State.prevLinterStates`). -/
initialize linterStatesRef : IO.Ref (Option (Array Command.LinterState)) ← IO.mkRef none

/-- What `elabCommandTopLevel` does after elaborating the top-level command `stx`, whose info trees are `trees` (as
when not asynchronous): Lean's linters, then its stateful linters from their states after the command before. -/
def lintCommand (trees : Array Elab.InfoTree) (stx : Syntax) : Command.CommandElabM Unit := do
  modify fun s => { s with infoState := { s.infoState with trees := trees.toPArray' } }
  withLogging do
    withoutModifyingEnv <| Command.runLinters stx
    unless (← Command.statefulLintersRef.get).isEmpty do
      let prev ← match ← linterStatesRef.get with
        | some p => pure p
        | none => Command.initialLinterStates
      let post ← withoutModifyingEnv <| Command.runStatefulLinters stx prev
      linterStatesRef.set (some post)

/-- The trees of `s`'s info state and `s` with them replaced by `ts`. -/
def commandInfoTrees (s : Command.State) : Array Elab.InfoTree := s.infoState.trees.toArray

def setCommandInfoTrees (s : Command.State) (ts : Array Elab.InfoTree) : Command.State :=
  { s with infoState := { s.infoState with trees := ts.toPArray' } }

/-- The metavariable context of native trees, whose terms have their metavariables instantiated. -/
def emptyMCtx (_ : Unit) : MetavarContext := {}

def parentDeclCtx (n : Name) : Elab.PartialContextInfo := .parentDeclCtx n

def autoImplicitCtx (xs : Array Expr) : Elab.PartialContextInfo := .autoImplicitCtx xs

/-- The first elaborator of syntax kind `kind` among the term (`cat` 0), command (1) or tactic (2) elaborators, the
one whose declaration an `ElabInfo` names. -/
def elaboratorOf (env : Environment) (cat : Nat) (kind : Name) : Name :=
  let first {γ} (a : KeyedDeclsAttribute γ) : Name :=
    (a.getEntries env kind).head?.map (·.declName) |>.getD .anonymous
  match cat with
  | 0 => first Term.termElabAttribute
  | 1 => first Command.commandElabAttribute
  | _ => first Tactic.tacticElabAttribute

end Leap
