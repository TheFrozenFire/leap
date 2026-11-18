/- Source tactic states from the stock frontend's InfoTrees, retaining the file's command prefix. -/
import Lean
open Lean Elab Frontend Parser

namespace Divergence

def goals (ctx : ContextInfo) (mctx : MetavarContext) (gs : List MVarId) : IO String := do
  if gs.isEmpty then return "no goals"
  ctx.runMetaM {} do
    setMCtx mctx
    let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
      (← addMessageContext (goalsToMessageData gs))
    return (← msg.toString).trimAscii.toString

partial def declarations (tree : InfoTree) : Array String := Id.run do
  match tree with
  | .context (.parentDeclCtx n) t => return #[n.toString] ++ declarations t
  | .context _ t => return declarations t
  | .node _ cs => return cs.toArray.flatMap declarations
  | .hole _ => return #[]

def dump (input : InputContext) (h : IO.FS.Handle) (tree : InfoTree) : IO Unit := do
  tree.visitM' (postNode := fun ctx info _ => do
    let .ofTacticInfo t := info | return
    let .original .. := t.stx.getHeadInfo | return
    let some range := t.stx.getRange? | return
    if range.start == range.stop then return
    let before ← goals ctx t.mctxBefore t.goalsBefore
    let after ← goals ctx t.mctxAfter t.goalsAfter
    h.putStrLn <| Json.compress <| Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx),
      ("line", (input.fileMap.toPosition range.start).line),
      ("kind", t.stx.getKind.toString),
      ("tactic", range.start.extract input.input range.stop),
      ("before", before), ("after", after),
      ("goalsBefore", t.goalsBefore.length), ("goalsAfter", t.goalsAfter.length)])

partial def loop (input : InputContext) (selector : String) (h : IO.FS.Handle)
    (metadata : System.FilePath) (msgs : System.FilePath) : FrontendM Unit := do
  updateCmdPos
  let state ← getCommandState
  let scope := state.scopes.head!
  let pmctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand input pmctx (← getParserState) state.messages
  setParserState ps
  setMessages messages
  if Parser.isTerminalCommand cmd then
    throw <| IO.userError s!"declaration or line not found: {selector}"
  elabCommandAtFrontend cmd
  let state ← getCommandState
  let info := state.infoState.substituteLazy.get
  let names := info.trees.toArray.flatMap declarations
  let some range := cmd.getRange? | throw <| IO.userError "command has no source range"
  let first := (input.fileMap.toPosition range.start).line
  let last := (input.fileMap.toPosition range.stop).line
  let selected := match selector.toNat? with
    | some line => first ≤ line && line ≤ last
    | none => names.any (fun n => n == selector || n.endsWith ("." ++ selector))
  if selected then
    IO.FS.writeFile metadata <| Json.compress <| Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx), ("line", first),
      ("declarations", toJson names)]
    for tree in info.trees.toArray do dump input h tree
    h.flush
    let texts ← state.messages.toList.mapM (·.toString)
    IO.FS.writeFile msgs (String.intercalate "\n" texts)
  else
    if state.messages.hasErrors then
      let texts ← state.messages.toList.mapM (·.toString)
      throw <| IO.userError (String.intercalate "\n" texts)
    modify fun s => { s with commandState.infoState.trees := {} }
    loop input selector h metadata msgs

unsafe def main (args : List String) : IO Unit := do
  let [mod, file, selector, out] := args |
    throw <| IO.userError "usage: TacticDump.lean MODULE FILE DECLARATION_OR_LINE OUT"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let input := Parser.mkInputContext input file
  let opts := ({} : Options).setBool `Elab.async true |>.setBool `linter.all false
  let (header, parserState, messages) ← Parser.parseHeader input
  let (env, messages) ← processHeader header opts messages input (mainModule := mod.toName)
  if messages.hasErrors then throw <| IO.userError "stock header import failed"
  let commandState := { Command.mkState env messages opts with infoState.enabled := true }
  let h ← IO.FS.Handle.mk (out ++ "/stock.jsonl") .write
  discard <| (loop input selector h (out ++ "/command.json") (out ++ "/stock.messages")).run { inputCtx := input }
    |>.run { commandState, parserState, cmdPos := parserState.pos }

end Divergence

unsafe def main := Divergence.main
