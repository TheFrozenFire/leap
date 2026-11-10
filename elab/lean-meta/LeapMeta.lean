module

public import Lean

/-!
Entry points of leap-elab's meta layer (`elab/META.md`), compiled by stock Lean to IR and run by its
interpreter. The environment, metavariable context and local context they receive are the engine's handles;
these functions only set up Lean's monad stack around a tactic elaborator.
-/

public section

namespace Leap
open Lean Elab Meta

/-- Run the tactic elaborator `tac` on `stx` with goals `goals`: the goals left, the metavariable context, the
next macro scope and the trace messages, or the error message. Fresh names start with `namePrefix`, distinct for
each run; `traces` names the trace classes to enable. The environment the tactic leaves is checked to be one. Messages print terms raw (`pp.raw`): their text is only
reported, and the delaborator would need the unexpanders of the whole import closure. -/
def runTactic (tac : Tactic.Tactic) (stx : Syntax) (env : Environment) (opts : Options) (traces : List Name) (mainModule currNamespace : Name)
    (openDecls : List OpenDecl) (lctx : LocalContext) (localInstances : LocalInstances) (mctx : MetavarContext)
    (goals : List MVarId) (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String (List MVarId × MetavarContext × Nat × String)) := do
  let opts := traces.foldl (fun o c => o.setBool (`trace ++ c) true) (opts.setBool `pp.raw true)
  let coreCtx : Core.Context := {
    fileName := "<leap>", fileMap := default, options := opts, currNamespace, openDecls, maxHeartbeats := 0,
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix } }
  -- An error the tactic throws is caught here, so that the traces it left are reported with it; internal
  -- exceptions (`unsupportedSyntax`) go on.
  let x : Tactic.TacticM (Except Exception (List MVarId)) := do
    try
      tac stx
      return .ok (← Tactic.getUnsolvedGoals)
    catch ex =>
      if let .internal .. := ex then throw ex
      return .error ex
  let m : TermElabM (Except Exception (List MVarId)) := x.run { elaborator := .anonymous } |>.run' { goals }
  let r ← ((m.run' {}).run { lctx, localInstances } { mctx }).toIO coreCtx coreState |>.toBaseIO
  match r with
  | .ok ((gs?, ms), s) =>
    let traceMsgs ← s.traceState.traces.toList.mapM fun t => t.msg.toString
    let gs ← match gs? with
      | .ok gs => pure gs
      | .error ex =>
        let msg ← ex.toMessageData.toString
        return .error (if traces.isEmpty then msg else msg ++ "\n[traces]\n" ++ String.intercalate "\n" traceMsgs)
    -- The lookup checks that the environment the tactic leaves is one (the meta layer's lookups trap on
    -- anything else).
    unless s.env.contains ``Nat do
      return .error "the environment the tactic leaves lacks Nat"
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> m.data.toString else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok (gs, ms.mctx, s.nextMacroScope, String.intercalate "\n" traceMsgs)
  | .error e => return .error (toString e)

/-- What `runTerm` gives: the term with the metavariable context, the next macro scope and the trace messages, or
that the elaborator postpones or rejects the syntax. -/
inductive TermResult where
  | term (e : Expr) (mctx : MetavarContext) (nextMacroScope : Nat) (traces : String)
  | postponed
  | unsupported

/-- Run the term elaborator `elabFn` on `stx` with expected type `expectedType?` in the local context `lctx`, its
pending synthetic metavariables synthesized: what `TermResult` says, or the error message. As `runTactic` otherwise. -/
def runTerm (elabFn : Term.TermElab) (stx : Syntax) (expectedType? : Option Expr) (env : Environment) (opts : Options)
    (traces : List Name) (mainModule currNamespace : Name) (openDecls : List OpenDecl) (lctx : LocalContext)
    (localInstances : LocalInstances) (mctx : MetavarContext) (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String TermResult) := do
  let opts := traces.foldl (fun o c => o.setBool (`trace ++ c) true) (opts.setBool `pp.raw true)
  let coreCtx : Core.Context := {
    fileName := "<leap>", fileMap := default, options := opts, currNamespace, openDecls, maxHeartbeats := 0,
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix } }
  let x : TermElabM (Except Exception (Option Expr ⊕ Unit)) := do
    try
      let e ← elabFn stx expectedType?
      Term.synthesizeSyntheticMVarsNoPostponing
      return .ok (.inl (some (← instantiateMVars e)))
    catch ex =>
      if let .internal id _ := ex then
        if id == postponeExceptionId then return .ok (.inl none)
        if id == unsupportedSyntaxExceptionId then return .ok (.inr ())
        throw ex
      return .error ex
  let r ← ((x.run' {}).run { lctx, localInstances } { mctx }).toIO coreCtx coreState |>.toBaseIO
  match r with
  | .ok ((e?, ms), s) =>
    let traceMsgs ← s.traceState.traces.toList.mapM fun t => t.msg.toString
    let e? ← match e? with
      | .ok (.inl e?) => pure e?
      | .ok (.inr ()) => return .ok .unsupported
      | .error ex =>
        let msg ← ex.toMessageData.toString
        return .error (if traces.isEmpty then msg else msg ++ "\n[traces]\n" ++ String.intercalate "\n" traceMsgs)
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> m.data.toString else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok <| match e? with
      | some e => .term e ms.mctx s.nextMacroScope (String.intercalate "\n" traceMsgs)
      | none => .postponed
  | .error e => return .error (toString e)

/-- The exception `throwError msg` raises. -/
def mkError (msg : String) : Exception :=
  .error .missing (MessageData.ofFormat (.text msg))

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

/-- Run the command elaborator `cmd` on `stx` in the scope given by `currNamespace`, `openDecls` and `opts`, public as
the native elaborator's declarations are unless `private`: the environment it leaves and the next macro scope, `none` when it rejects the syntax (`unsupportedSyntax`), or the
error messages. Fresh names start with `namePrefix`. -/
def runCommand (cmd : Command.CommandElab) (stx : Syntax) (env : Environment) (opts : Options)
    (mainModule currNamespace : Name) (openDecls : List OpenDecl) (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String (Option (Environment × Nat))) := do
  let ctx : Command.Context := {
    fileName := "<leap>", fileMap := default, quotContext? := mainModule, currMacroScope := nextMacroScope,
    snap? := none, cancelTk? := none }
  let s : Command.State := { Command.mkState env {} opts with
    scopes := [{ header := "", opts, currNamespace, openDecls, isPublic := true }]
    nextMacroScope := nextMacroScope + 1, ngen := { namePrefix } }
  let r ← ((cmd stx).run ctx |>.run s).toBaseIO
  match r with
  | .ok ((), s) =>
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> m.data.toString else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok (some (s.env, s.nextMacroScope))
  | .error e =>
    if let .internal id _ := e then
      if id == unsupportedSyntaxExceptionId then return .ok none
    return .error (← e.toMessageData.toString)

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

/-- Run attribute `attrName`'s handler on `decl` with the attribute's syntax `stx` and kind `kind`, as `runCommand` runs a
command (the handler under `withExporting` when `decl` is public, as Lean runs it). -/
def runAttribute (attrName decl : Name) (stx : Syntax) (kind : AttributeKind) (env : Environment) (opts : Options)
    (mainModule currNamespace : Name) (openDecls : List OpenDecl) (nextMacroScope : Nat) (namePrefix : Name) :
    IO (Except String (Option (Environment × Nat))) :=
  runCommand (fun _ => do
      let attr ← ofExcept (getAttributeImpl (← getEnv) attrName)
      Command.liftCoreM <| withExporting (isExporting := !isPrivateName decl) <| attr.add decl stx kind)
    stx env opts mainModule currNamespace openDecls nextMacroScope namePrefix

/-- The entries of the current module that extension `ext` exports (its `exportEntriesFn` on `env`'s state). -/
unsafe def moduleEntriesUnsafe (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
    Array EnvExtensionEntry :=
  (ext.exportEntriesFn env (ext.getState env)).private

@[implemented_by moduleEntriesUnsafe]
opaque moduleEntries (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :
  Array EnvExtensionEntry

unsafe def eqnsEntryUnsafe (e : EnvExtensionEntry) : Name × Array Name := unsafeCast e

/-- An entry of Mathlib's `eqnsAttribute` (a declaration and its equation theorems). -/
@[implemented_by eqnsEntryUnsafe]
opaque eqnsEntry (e : EnvExtensionEntry) : Name × Array Name

/-- The entries `env` adds beyond `env₀` to the current module's entries of the persistent extension named `n`. -/
def newModuleEntries (env₀ env : Environment) (n : Name) : IO (Array EnvExtensionEntry) := do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == n) | return #[]
  let es := moduleEntries env ext
  return es.extract (moduleEntries env₀ ext).size es.size

/-- The name of `grind`'s private `symbolPrioExt`. -/
def grindSymbolPrioExtName : Name := `Lean.Meta.Grind.symbolPrioExt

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

/-- A term of a `grind` record: bound variables as indices, no binder names, metadata maps dropped. -/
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
  | .mdata _ e => Json.mkObj [("mdata", exprJson e)]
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
  | c => Json.mkObj [("unexported", toString (repr c))]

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

/-- The name of Lean's private `namespacesExt`. -/
def namespacesExtName : Name :=
  Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Namespace") 0) "Lean") "namespacesExt"

/-- The names of the extensions `newRecords` takes records from. -/
def recordExtensions : IO (Array Name) := do
  let procs := (← Simp.simprocExtensionMapRef.get).toArray
  return (← simpSets).map (·.2.ext.name) ++ procs.map (·.2.ext.name) ++
    #[instanceExtension.ext.name, reducibilityExtraExt.ext.name, reducibilityCoreExt.name, protectedExt.name,
      namespacesExtName, `eqnsAttribute, grindSymbolPrioExtName] ++ (← grindExtensions).map (·.2.ext.name)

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
  return out

/-- This file's text as it was built, which the meta layer checks against the text it was compiled with. -/
def sourceText : String := include_str "LeapMeta.lean"

end Leap
