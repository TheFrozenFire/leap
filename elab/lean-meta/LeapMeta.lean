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

/-- Run the tactic elaborator `tac` on `stx` with goals `goals`: the goals left, the metavariable context and
the next macro scope, or the error message. Fresh names start with `namePrefix`, distinct for each run. -/
def runTactic (tac : Tactic.Tactic) (stx : Syntax) (env : Environment) (opts : Options) (mainModule currNamespace : Name)
    (openDecls : List OpenDecl) (lctx : LocalContext) (localInstances : LocalInstances) (mctx : MetavarContext)
    (goals : List MVarId) (nextMacroScope : Nat) (namePrefix : Name) : IO (Except String (List MVarId × MetavarContext × Nat)) := do
  let coreCtx : Core.Context := {
    fileName := "<leap>", fileMap := default, options := opts, currNamespace, openDecls, maxHeartbeats := 0,
    quotContext := mainModule, currMacroScope := nextMacroScope }
  let coreState : Core.State := { env, nextMacroScope := nextMacroScope + 1, ngen := { namePrefix } }
  let x : Tactic.TacticM (List MVarId) := do
    tac stx
    Tactic.getUnsolvedGoals
  let m : TermElabM (List MVarId) := x.run { elaborator := .anonymous } |>.run' { goals }
  let r ← ((m.run' {}).run { lctx, localInstances } { mctx }).toIO coreCtx coreState |>.toBaseIO
  match r with
  | .ok ((gs, ms), s) =>
    if s.messages.hasErrors then
      let msgs ← s.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> m.data.toString else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok (gs, ms.mctx, s.nextMacroScope)
  | .error e => return .error (toString e)

/-- The exception `throwError msg` raises. -/
def mkError (msg : String) : Exception :=
  .error .missing (MessageData.ofFormat (.text msg))

end Leap
