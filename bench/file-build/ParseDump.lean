/-
`lean --load-dynlib=libinstructions.so --run ParseDump.lean MODULE FILE OUT [--state]`: stock Lean 4.35's
parse of a source file, the reference for leap's parser (../file-build.md). The file is processed as the
frontend does (header, then each command parsed and elaborated in turn, so that the notations, syntax and
macros a command declares are in force for the next), and OUT gets one JSON line for the header and one per
command: the syntax tree with its source information, and the user instructions `Parser.parseCommand` took
on the calling thread; a last line counts the elaboration's errors, which should be none.

With `--state`, each line also carries the change the command made to the active parser state (tokens,
categories, and the parsers of each category with leading/trailing and priority). That change is measurement
scaffolding for the parse diff only (`LEAP_PARSE_STOCK_STATE_SCAFFOLD` on leap's side), never a source for
building a file.
-/
import Lean
open Lean Elab Frontend Parser

@[extern "l_Leap_instructions"] opaque Leap.instructions : BaseIO Nat

def nameJ (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

/-- Source information: `["o", leading start, pos, trailing stop, end]`, `["s", pos, end, canonical]`, or null. -/
def infoJ : SourceInfo → Json
  | .original lead pos trail endPos =>
    Json.arr #["o", lead.startPos.byteIdx, pos.byteIdx, trail.stopPos.byteIdx, endPos.byteIdx]
  | .synthetic pos endPos canonical => Json.arr #["s", pos.byteIdx, endPos.byteIdx, canonical]
  | .none => Json.null

partial def stxJ : Syntax → Json
  | .missing => Json.null
  | .atom i v => Json.mkObj [("a", v), ("s", infoJ i)]
  | .ident i _ v pre => Json.mkObj [("i", nameJ v), ("s", infoJ i), ("p", Json.arr (pre.map preJ).toArray)]
  | .node i k args =>
    let base := [("k", nameJ k), ("c", Json.arr (args.map stxJ))]
    Json.mkObj (if i matches .none then base else base ++ [("s", infoJ i)])
where
  preJ : Syntax.Preresolved → Json
    | .namespace ns => Json.mkObj [("ns", nameJ ns)]
    | .decl n fs => Json.mkObj [("decl", nameJ n), ("fields", Json.arr (fs.map Json.str).toArray)]

/-! ## The active parser state, for the scaffolding -/

structure Snap where
  tokens : Std.HashSet String := {}
  /-- Per category: its declaration, leading-ident behavior, and its parsers by kind with leading flag and priority. -/
  cats : Std.HashMap Name (Name × String × Std.HashMap Name (Bool × Nat)) := {}

def behaviorStr : LeadingIdentBehavior → String
  | .default => "default" | .symbol => "symbol" | .both => "both"

/-- The leading flag and priority of the parser whose kinds include `k`, from the category's tables. -/
def prioOf (t : PrattParsingTables) (k : Name) : Option (Bool × Nat) := Id.run do
  let has (p : Parser) := (p.info.collectKinds {}).contains k
  for (_, ps) in t.leadingTable do
    for (p, prio) in ps do
      if has p then return some (true, prio)
  for (p, prio) in t.leadingParsers do
    if has p then return some (true, prio)
  for (_, ps) in t.trailingTable do
    for (p, prio) in ps do
      if has p then return some (false, prio)
  for (p, prio) in t.trailingParsers do
    if has p then return some (false, prio)
  return none

def snap (env : Environment) : Snap := Id.run do
  let s := parserExtension.getState env
  let mut out : Snap := { tokens := Std.HashSet.ofArray s.tokens.values }
  for (c, cat) in s.categories.toList do
    let mut ps : Std.HashMap Name (Bool × Nat) := {}
    for (k, _) in cat.kinds.toList do
      ps := ps.insert k ((prioOf cat.tables k).getD (true, 0))
    out := { out with cats := out.cats.insert c (cat.declName, behaviorStr cat.behavior, ps) }
  return out

def delta (a b : Snap) : Json := Id.run do
  let tokAdd := b.tokens.toArray.filter (!a.tokens.contains ·)
  let tokDel := a.tokens.toArray.filter (!b.tokens.contains ·)
  let mut cats : Array Json := #[]
  for (c, (decl, beh, ps)) in b.cats.toList do
    let old := (a.cats.get? c).map (·.2.2)
    let added := ps.toArray.filter fun (k, _) => !(old.getD {}).contains k
    let removed := (old.getD {}).toArray.filter fun (k, _) => !ps.contains k
    if old.isNone || !added.isEmpty || !removed.isEmpty then
      cats := cats.push <| Json.mkObj [("cat", nameJ c), ("decl", nameJ decl), ("behavior", beh), ("new", old.isNone),
        ("add", Json.arr (added.map fun (k, l, p) => Json.arr #[nameJ k, l, p])),
        ("del", Json.arr (removed.map fun (k, _) => nameJ k))]
  for (c, _) in a.cats.toList do
    unless b.cats.contains c do
      cats := cats.push <| Json.mkObj [("cat", nameJ c), ("gone", true)]
  return Json.mkObj [("tokAdd", Json.arr (tokAdd.map Json.str)), ("tokDel", Json.arr (tokDel.map Json.str)), ("cats", Json.arr cats)]

/-! ## The frontend loop -/

unsafe def samePtrImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
/-- Whether `a` and `b` are the same object: an unchanged parser state stays the same object. -/
@[implemented_by samePtrImpl] def samePtr {α : Type} (_a _b : α) : Bool := false

/-- Parse each command, counting the parse's instructions, elaborate it, and write its line. -/
partial def loop (withState : Bool) (inputCtx : InputContext) (h : IO.FS.Handle) (prev : IO.Ref Snap) : FrontendM Unit := do
  let cmdState ← getCommandState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let stateBefore := parserExtension.getState cmdState.env
  let i₀ ← Leap.instructions
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx (← getParserState) cmdState.messages
  -- The count after the parse depends on its result, so the parse cannot move past it.
  let i₁ ← if cmd.getNumArgs + ps.pos.byteIdx == 0 then pure 0 else Leap.instructions
  setParserState ps
  setMessages msgs
  elabCommandAtFrontend cmd
  let env' := (← getCommandState).env
  let mut fields := [("stx", stxJ cmd), ("instr", toJson (i₁ - i₀))]
  if withState && !(samePtr stateBefore (parserExtension.getState env')) then
    let b := snap env'
    fields := fields ++ [("state", delta (← prev.get) b)]
    prev.set b
  h.putStrLn <| Json.compress <| Json.mkObj fields
  unless Parser.isTerminalCommand cmd do
    loop withState inputCtx h prev

unsafe def main (args : List String) : IO Unit := do
  let (module, file, out, withState) ← match args with
    | [m, f, o] => pure (m, f, o, false)
    | [m, f, o, "--state"] => pure (m, f, o, true)
    | _ => throw <| IO.userError "usage: ParseDump.lean MODULE FILE OUT [--state]"
  initSearchPath (← findSysroot)
  -- The imported modules' environment extensions are loaded only with initializers enabled.
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let opts : Options := {}
  let i₀ ← Leap.instructions
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let i₁ ← if header.raw.getNumArgs + parserState.pos.byteIdx == 0 then pure 0 else Leap.instructions
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw <| IO.userError s!"{file}: the header does not import"
  let env := env.setMainModule module.toName
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn <| Json.compress <| Json.mkObj [("header", stxJ header), ("instr", i₁ - i₀), ("bytes", input.utf8ByteSize)]
  let commandState := Command.mkState env messages opts
  let prev ← IO.mkRef (if withState then snap env else {})
  let (_, st) ← (loop withState inputCtx h prev).run { inputCtx } |>.run { commandState, parserState, cmdPos := parserState.pos }
  -- The elaboration's errors: none expected, as the project builds.
  let errs := st.commandState.messages.toList.filter (·.severity == .error)
  h.putStrLn <| Json.compress <| Json.mkObj [("errors", errs.length)]
  for m in errs.take 5 do IO.eprintln (← m.toString)
  h.flush
