/-
`lean --run PPDump.lean MODULE FILE OUT`: stock Lean 4.35's pretty printing in a source file, the reference for
leap's pretty printer. The file is processed as the frontend does; every expression the pretty printer prints
(`ppExprWithInfos`, which messages' embedded expressions go through) gets a JSON line with the command it is in,
the delaborated syntax (`delabCore`'s, before sanitizing, parenthesizing and formatting) and the text it prints to
at the default width (and the syntax sanitized and parenthesized, which the formatter formats); every `#guard_msgs` gets a line with the command and its expected messages (its doc
comment, which the messages match, the project building).
-/
import Lean
open Lean Elab Frontend Parser PrettyPrinter

def nameJ (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def preJ : Syntax.Preresolved → Json
  | .namespace ns => Json.mkObj [("ns", nameJ ns)]
  | .decl n fs => Json.mkObj [("decl", nameJ n), ("fields", Json.arr (fs.map Json.str).toArray)]

/-- Source information: `["o", leading start, pos, trailing stop, end]`, `["s", pos, end, canonical]`, or null. -/
def infoJ : SourceInfo → Json
  | .original lead pos trail endPos =>
    Json.arr #["o", lead.startPos.byteIdx, pos.byteIdx, trail.stopPos.byteIdx, endPos.byteIdx]
  | .synthetic pos endPos canonical => Json.arr #["s", pos.byteIdx, endPos.byteIdx, canonical]
  | .none => Json.null

partial def stxJ : Syntax → Json
  | .missing => Json.null
  | .atom i v => Json.mkObj [("a", v), ("s", infoJ i)]
  | .ident i raw v pre => Json.mkObj [("i", nameJ v), ("r", raw.toString), ("s", infoJ i), ("p", Json.arr (pre.map preJ).toArray)]
  | .node i k args =>
    let base := [("k", nameJ k), ("c", Json.arr (args.map stxJ))]
    Json.mkObj (if i matches .none then base else base ++ [("s", infoJ i)])

/-- The pretty printer, recording what it prints to `h`, in the command `command` counts (from 1; the header is
0). -/
def recording (h : IO.FS.Handle) (command : IO.Ref Nat) (orig : PPFns) : PPFns := { orig with
  ppExprWithInfos := fun ctx e => do
    let r ← orig.ppExprWithInfos ctx e
    -- `ppTerm`'s steps: the delaborated syntax, sanitized and parenthesized, then formatted.
    let delab : IO (Syntax × Syntax) := ctx.runMetaM do
      let lctx := (← getLCtx).sanitizeNames.run' { options := (← getOptions) }
      Meta.withLCtx' lctx do
        let (stx, _) ← delabCore e {} Delaborator.delab
        let sanitized := (sanitizeSyntax stx).run' { options := (← getOptions) }
        return (stx.raw, ← parenthesizeCategory `term sanitized)
    match ← delab.toBaseIO with
    | .ok (stx, paren) =>
      h.putStrLn <| Json.compress <| Json.mkObj
        [("pp", Json.mkObj [("command", (← command.get)), ("delab", stxJ stx), ("paren", stxJ paren), ("text", r.fmt.pretty)])]
    | .error ex =>
      h.putStrLn <| Json.compress <| Json.mkObj [("pp", Json.mkObj [("command", (← command.get)), ("error", toString ex)])]
    return r }

partial def loop (inputCtx : InputContext) (h : IO.FS.Handle) (command : IO.Ref Nat) : FrontendM Unit := do
  let cmdState ← getCommandState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx (← getParserState) cmdState.messages
  setParserState ps
  setMessages msgs
  command.modify (· + 1)
  if cmd.isOfKind ``Lean.guardMsgsCmd then
    let doc := cmd[0].getOptional?.map fun d => d[1].getAtomVal
    h.putStrLn <| Json.compress <| Json.mkObj
      [("guard", Json.mkObj [("command", (← command.get)), ("expected", toJson doc),
        ("line", (inputCtx.fileMap.toPosition (cmd.getPos?.getD 0)).line)])]
  elabCommandAtFrontend cmd
  unless Parser.isTerminalCommand cmd do
    loop inputCtx h command

unsafe def main (args : List String) : IO Unit := do
  let (module, file, out) ← match args with
    | [m, f, o] => pure (m, f, o)
    | _ => throw <| IO.userError "usage: PPDump.lean MODULE FILE OUT"
  let h ← IO.FS.Handle.mk out .write
  -- Before any environment is made: the pretty printer of an environment is the one at its creation.
  let command ← IO.mkRef 0
  ppFnsRef.modify (recording h command)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let opts : Options := {}
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw <| IO.userError s!"{file}: the header does not import"
  let env := env.setMainModule module.toName
  let commandState := Command.mkState env messages opts
  let (_, st) ← (loop inputCtx h command).run { inputCtx } |>.run { commandState, parserState, cmdPos := parserState.pos }
  let errs := st.commandState.messages.toList.filter (·.severity == .error)
  h.putStrLn <| Json.compress <| Json.mkObj [("errors", errs.length)]
  for m in errs.take 5 do IO.eprintln (← m.toString)
  h.flush
