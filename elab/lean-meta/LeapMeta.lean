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

/-- This file's text as it was built, which the meta layer checks against the text it was compiled with. -/
def sourceText : String := include_str "LeapMeta.lean"

end Leap
