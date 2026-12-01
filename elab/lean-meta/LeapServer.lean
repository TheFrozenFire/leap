/-
Leap LSP request adapter: wraps leap's per-command snapshots and frozen InfoTrees
as a stock `Lean.Server.FileWorker.EditableDocument` + `RequestContext` so stock's
hover, go-to-definition, plain goal, interactive goal, interactive diagnostics, and
RPC handlers run directly on `lean-rt`.
-/
import Lean.Server.CodeActions.UnknownIdentifier
import Lean.Server.Completion.ImportCompletion
import Lean.Server.FileWorker.RequestHandling
import Lean.Server.FileWorker.WidgetRequests
import Lean.Server.GoTo
import Lean.Server.References
import Lean.Server.Rpc.RequestHandling
import Lean.Widget.UserWidget

namespace LeapServer

open Lean
open Lean.Lsp
open Lean.Server
open Lean.Server.FileWorker
open Lean.Widget

/-- Global per-worker RPC sessions map (mirrors `FileWorker.WorkerState.rpcSessions`). -/
initialize rpcSessionsRef : IO.Ref (Std.TreeMap UInt64 (IO.Ref RpcSession)) ← IO.mkRef {}

/-- Cached available import names for `textDocument/completion` in file headers. -/
initialize availableImportsRef : IO.Ref (Option ImportCompletion.AvailableImports) ← IO.mkRef none

/-- Per-command (or header) snapshot input supplied by leap's Rust file worker. -/
structure SnapInput where
  stx : Syntax
  endPos : Nat
  env : Environment
  infoTrees : Array Elab.InfoTree

def mkSnapInput (stx : Syntax) (endPos : Nat) (env : Environment) (infoTrees : Array Elab.InfoTree) : SnapInput :=
  { stx, endPos, env, infoTrees }

def mkFileMap (src : String) : FileMap :=
  src.toFileMap

def msgToInteractiveDiag (text : FileMap) (msg : Message) (hasWidgets : Bool) : IO InteractiveDiagnostic :=
  Widget.msgToInteractiveDiagnostic text msg hasWidgets

def mkStickyDiag (text : FileMap) (msg : String) : InteractiveDiagnostic := {
  range := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
  fullRange? := some ⟨⟨0, 0⟩, text.utf8PosToLspPos text.source.rawEndPos⟩
  severity? := some .information
  message := .text msg
}

def parseInitParams (jsonStr : String) : IO InitializeParams := do
  match Json.parse jsonStr >>= fromJson? with
  | .ok p => return p
  | .error _ => return { capabilities := {} }

private def combineInfoTrees (fileMap : FileMap) (env : Environment) (stx : Syntax)
    (trees : Array Elab.InfoTree) : Elab.InfoTree :=
  let defaultCtx : Elab.CommandContextInfo := {
    env, cmdEnv? := some env, fileMap, mctx := {}, currNamespace := .anonymous, openDecls := [], options := {}, ngen := {}
  }
  if h : trees.size = 1 then
    match trees[0] with
    | .context (.commandCtx cc) t => Elab.InfoTree.context (.commandCtx { cc with env, cmdEnv? := some env }) t
    | t => Elab.InfoTree.context (.commandCtx defaultCtx) t
  else
    let cc := trees.findSome? (fun | .context (.commandCtx cc) _ => some { cc with env, cmdEnv? := some env } | _ => none) |>.getD defaultCtx
    let inner := Elab.InfoTree.node
      (Elab.Info.ofCommandInfo { elaborator := .anonymous, stx })
      (trees.foldl (init := .empty) (·.push ·))
    Elab.InfoTree.context (.commandCtx cc) inner

private def mkCmdState (env : Environment) (tree : Elab.InfoTree) : Elab.Command.State :=
  { Elab.Command.mkState env with
    infoState := { enabled := true, trees := PersistentArray.empty.push tree } }

private def mkCmdParsedSnap (fileMap : FileMap) (s : SnapInput)
    (next? : Option (Language.SnapshotTask Language.Lean.CommandParsedSnapshot)) :
    Language.Lean.CommandParsedSnapshot :=
  let tree := combineInfoTrees fileMap s.env s.stx s.infoTrees
  let cmdState := mkCmdState s.env tree
  let leaf : Language.SnapshotLeaf := {
    desc := "command infoTree"
    diagnostics := .empty
    infoTree? := some tree
  }
  let resSnap : Language.Lean.CommandResultSnapshot := {
    desc := "command result"
    diagnostics := .empty
    cmdState
  }
  let elabSnap : Language.Lean.CommandElaboratingSnapshot := {
    desc := "command elab"
    diagnostics := .empty
    elabSnap := .finished none (Language.DynamicSnapshot.ofTyped (default : Language.SnapshotLeaf))
    resultSnap := .finished (some s.stx) resSnap
    infoTreeSnap := .finished (some s.stx) leaf
    reportSnap := .finished none { element := default, children := #[] }
  }
  {
    desc := "command parsed"
    diagnostics := .empty
    stx := s.stx
    parserState := { pos := ⟨s.endPos⟩, recovering := false }
    elabSnap
    nextCmdSnap? := next?
  }

def buildDocument
    (uri : String)
    (mod : Name)
    (version : Nat)
    (text : FileMap)
    (header : SnapInput)
    (snaps : Array SnapInput)
    (diags : Array InteractiveDiagnostic)
    (stickyDiags : Array InteractiveDiagnostic) : IO EditableDocument := do
  let docMeta : DocumentMeta := {
    uri
    mod
    version
    text
    dependencyBuildMode := .never
  }
  let headerTree := combineInfoTrees text header.env header.stx header.infoTrees
  let headerCmdState := mkCmdState header.env headerTree
  let terminalSnap : Language.Lean.CommandParsedSnapshot :=
    mkCmdParsedSnap text {
      stx := mkNode ``Parser.Command.eoi #[mkAtom ""]
      endPos := text.source.rawEndPos.byteIdx
      env := (snaps.back?.map (·.env)).getD header.env
      infoTrees := #[]
    } none
  let firstCmd : Language.Lean.CommandParsedSnapshot :=
    snaps.foldr (init := terminalSnap) fun s next =>
      mkCmdParsedSnap text s (some (.finished (some next.stx) next))
  let headerMetaLeaf : Language.SnapshotLeaf := {
    desc := "header meta"
    diagnostics := .empty
    infoTree? := some headerTree
  }
  let headerProcessed : Language.Lean.HeaderProcessedSnapshot := {
    desc := "header processed"
    diagnostics := .empty
    metaSnap := .finished (some header.stx) headerMetaLeaf
    result? := some {
      cmdState := headerCmdState
      firstCmdSnap := .finished (some firstCmd.stx) firstCmd
    }
  }
  let initSnap : Language.Lean.InitialSnapshot := {
    desc := "header parsed"
    diagnostics := .empty
    metaSnap := .finished (some header.stx) headerMetaLeaf
    ictx := docMeta.mkInputContext
    stx := header.stx
    result? := some {
      parserState := { pos := ⟨header.endPos⟩, recovering := false }
      processedSnap := .finished (some header.stx) headerProcessed
    }
  }
  let stickyPArray := stickyDiags.foldl (init := PersistentArray.empty) (·.push ·)
  let stickyDiagsRef ← IO.mkRef stickyPArray
  let diagsPArray := diags.foldl (init := PersistentArray.empty) (·.push ·)
  let diagnosticsMutex ← Std.Mutex.new {
    stickyDiagsRef
    diags := diagsPArray
    isIncremental := false
    publishedDiagsAmount := diags.size
  }
  return {
    «meta» := docMeta
    initSnap
    diagnosticsMutex
    reporter := .pure ()
  }

private def expireRpcSessions : IO Unit := do
  let sessions ← rpcSessionsRef.get
  let mut alive := sessions
  for (id, seshRef) in sessions do
    if ← (← seshRef.get).hasExpired then
      alive := alive.erase id
  rpcSessionsRef.set alive

private def mkRequestContext (doc : EditableDocument) (initParams : InitializeParams) : IO RequestContext := do
  expireRpcSessions
  let rpcSessions ← rpcSessionsRef.get
  let cancelTk ← RequestCancellationToken.new
  let hLog ← IO.getStderr
  let emitter : ServerRequestEmitter := fun _ _ =>
    pure <| ServerTask.pure (.failure .methodNotFound "server requests unsupported")
  return {
    rpcSessions
    doc
    hLog
    initParams
    cancelTk
    serverRequestEmitter := emitter
  }

private def encodeOk (j : Json) : String :=
  (Json.mkObj [("ok", j)]).compress

private def encodeErr (code : JsonRpc.ErrorCode) (message : String) : String :=
  (Json.mkObj [("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]).compress

private def runRequestJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM (RequestTask α)) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok task =>
    match task.get with
    | .error e => return encodeErr e.code e.message
    | .ok val => return encodeOk (toJson val)

private def runDirectJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM α) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok val => return encodeOk (toJson val)

private def parseJsonParam [FromJson α] (paramsJson : String) : Except RequestError α :=
  match Json.parse paramsJson with
  | .error e => .error (.invalidParams s!"Invalid JSON: {e}")
  | .ok j => Server.parseRequestParams α j

def rpcConnect (newId : UInt64) (initParams : InitializeParams) : IO String := do
  expireRpcSessions
  let wireFormat := initParams.capabilities.rpcWireFormat
  let newSesh : RpcSession := {
    objects := { wireFormat }
    expireTime := (← IO.monoMsNow) + RpcSession.keepAliveTimeMs
  }
  let newSeshRef ← IO.mkRef newSesh
  rpcSessionsRef.modify (·.insert newId newSeshRef)
  let resp : Lsp.RpcConnected := { sessionId := newId }
  return encodeOk (toJson resp)

def rpcKeepAlive (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcKeepAliveParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    seshRef.modify (·.keptAlive (← IO.monoMsNow))

def rpcRelease (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcReleaseParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    let monoMsNow ← IO.monoMsNow
    let wireFormat ← seshRef.modifyGet fun st =>
      (st.objects.wireFormat, st.keptAlive monoMsNow)
    for ref in p.refs do
      if let .ok ptr := ref.getObjVal? wireFormat.refFieldName >>= fromJson? then
        seshRef.modify fun st =>
          let (_, objects) := rpcReleaseRef ⟨ptr⟩ |>.run st.objects
          { st with objects }

def handleHover (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := HoverParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleHover p)

def handleDefinition (doc : EditableDocument) (initParams : InitializeParams) (kind : Nat) (paramsJson : String) : IO String := do
  let goToKind : GoToKind := match kind with
    | 0 => .declaration
    | 2 => .type
    | _ => .definition
  match parseJsonParam (α := TextDocumentPositionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    runRequestJson doc initParams do
      let t ← FileWorker.handleDefinition goToKind p
      return t.mapCheap fun
        | .error e => .error e
        | .ok links => .ok (links.map (·.toLocationLink))

def handlePlainGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainGoal p)

def handlePlainTermGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainTermGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainTermGoal p)

private def handleGetInteractiveDiagnostics (doc : EditableDocument) (params : GetInteractiveDiagnosticsParams) :
    IO (Array InteractiveDiagnostic) := do
  let allDiags ← doc.collectCurrentDiagnostics
  return PersistentArray.toArray <| allDiags.filter fun diag =>
    let r := diag.fullRange
    let diagStartLine := r.start.line
    let diagEndLine :=
      if r.end.character == 0 then r.end.line else r.end.line + 1
    params.lineRange?.all fun ⟨s, e⟩ =>
      s ≤ diagStartLine ∧ diagStartLine < e ∨
      diagStartLine ≤ s ∧ s < diagEndLine

def handleRpcCall (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := Lsp.RpcCallParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    expireRpcSessions
    if p.method == `Lean.Widget.getInteractiveDiagnostics then
      let some seshRef := (← rpcSessionsRef.get).get? p.sessionId
        | return encodeErr .rpcNeedsReconnect "Outdated RPC session"
      let monoMsNow ← IO.monoMsNow
      seshRef.modify (·.keptAlive monoMsNow)
      match Server.parseRequestParams GetInteractiveDiagnosticsParams p.params with
      | .error e => return encodeErr e.code e.message
      | .ok diagParams =>
        let resp ← handleGetInteractiveDiagnostics doc diagParams
        let encoded ← seshRef.modifyGet fun st =>
          rpcEncode resp st.objects |>.map (·) ({ st with objects := · })
        return encodeOk encoded
    else
      runRequestJson doc initParams (Server.handleRpcCall p)

def handleCompletion (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    if ImportCompletion.isImportCompletionRequest doc.meta.text ⟨doc.initSnap.stx⟩ p then
      let avail ← match ← availableImportsRef.get with
        | some a => pure a
        | none =>
          let a ← ImportCompletion.collectAvailableImportsFromSrcSearchPath
          availableImportsRef.set (some a)
          pure a
      let list := ImportCompletion.find doc.meta.uri p.position doc.meta.text ⟨doc.initSnap.stx⟩ avail
      return encodeOk (toJson list)
    else
      let rc ← mkRequestContext doc initParams
      match ← ((FileWorker.handleCompletion p).run rc).toBaseIO with
      | .error e => return encodeErr e.code e.message
      | .ok task =>
        match task.get with
        | .error e => return encodeErr e.code e.message
        | .ok val => return "{\"ok\":" ++ val.compressFast ++ "}"

def handleCompletionItemResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionItem) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleCompletionItemResolve p)

def handleDocumentHighlight (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentHighlightParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentHighlight p)

def handleDocumentSymbol (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentSymbolParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentSymbol p)

def handleFoldingRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := FoldingRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleFoldingRange p)

def handleSignatureHelp (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SignatureHelpParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSignatureHelp p)

def handleSemanticTokensFull (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SemanticTokensParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runDirectJson doc initParams do
    let (resp, _) ← FileWorker.handleSemanticTokensFull p ⟨⟩
    return resp.response

def handleSemanticTokensRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SemanticTokensRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSemanticTokensRange p)

def handleInlayHints (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := InlayHintParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runDirectJson doc initParams do
    let (resp, _) ← FileWorker.handleInlayHints p FileWorker.InlayHintState.init
    return resp.response

def handleCodeAction (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeActionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (Server.handleCodeAction p)

def handleCodeActionResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeAction) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (Server.handleCodeActionResolve p)

private def serializeRefLoc (loc : Lsp.RefInfo.Location) : Json :=
  Json.mkObj [
    ("startLine", toJson loc.startPosLine),
    ("startChar", toJson loc.startPosCharacter),
    ("endLine", toJson loc.endPosLine),
    ("endChar", toJson loc.endPosCharacter),
    ("parentDecl", match loc.parentDecl? with | some s => toJson s | none => Json.null)
  ]

private def serializeRefEntry (ident : Lsp.RefIdent) (info : Lsp.RefInfo) : Json :=
  let identJson := match ident with
    | .const m n => Json.mkObj [("kind", "c"), ("m", toJson m), ("n", toJson n)]
    | .fvar m i  => Json.mkObj [("kind", "f"), ("m", toJson m), ("i", toJson i)]
  Json.mkObj [
    ("ident", identJson),
    ("definition", match info.definition? with | some l => serializeRefLoc l | none => Json.null),
    ("usages", Json.arr (info.usages.map serializeRefLoc))
  ]

def collectModuleRefs (doc : EditableDocument) : IO String := do
  let mut trees : Array Elab.InfoTree := #[]
  if let some t := doc.initSnap.metaSnap.get.infoTree? then
    trees := trees.push t
  let mut cur? := doc.initSnap.result?.bind fun r =>
    r.processedSnap.get.result?.map fun pr => pr.firstCmdSnap.get
  while let some snap := cur? do
    if let some t := snap.elabSnap.infoTreeSnap.get.infoTree? then
      trees := trees.push t
    cur? := snap.nextCmdSnap?.map (·.get)
  let (references, decls) ← findModuleRefs doc.meta.text trees (localVars := true) |>.toLspModuleRefs
  let directImports := collectImports ⟨doc.initSnap.stx⟩
  let importsJson := directImports.map fun i =>
    Json.mkObj [
      ("module", toJson i.module),
      ("isPrivate", toJson i.isPrivate),
      ("isAll", toJson i.isAll),
      ("isMeta", toJson i.isMeta)
    ]
  let mut refEntries : Array Json := #[]
  for (ident, info) in references do
    refEntries := refEntries.push (serializeRefEntry ident info)
  let payload := Json.mkObj [
    ("version", toJson doc.meta.version),
    ("module", toJson doc.meta.mod.toString),
    ("isSetupFailure", toJson false),
    ("directImports", Json.arr importsJson),
    ("references", Json.arr refEntries),
    ("decls", toJson decls)
  ]
  return payload.compress

end LeapServer
