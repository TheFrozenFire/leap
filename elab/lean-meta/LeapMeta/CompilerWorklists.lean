module

public import Lean
import all Lean.Compiler.LCNF.InferBorrow
import all Lean.Compiler.LCNF.ElimDeadBranches
import all Lean.Compiler.LCNF.Visibility

public section

namespace Leap.BorrowWorklist

open Lean Lean.Compiler.LCNF Lean.Compiler.LCNF.ImpureType

/-- Ownership is monotone. Each edge propagates ownership from a variable to one
of its uses, subject to the destination's explicit borrow annotation. -/
private structure Constraints where
  owners : FVarIdHashSet := {}
  queue : Array FVarId := #[]
  edges : Std.HashMap FVarId (List FVarId) := {}

private structure Context where
  params : ParamMap
  decl : Name := .anonymous
  inScope : FVarIdSet := {}

private abbrev BuildM := ReaderT Context (StateRefT Constraints CompilerM)

private def seed (x : FVarId) (reason : OwnReason) : BuildM Unit := do
  if reason.isForced || !(← read).params.annotatedBorrows.contains x then
    modify fun state =>
      if state.owners.contains x then state
      else { state with owners := state.owners.insert x, queue := state.queue.push x }

private def edge (src dst : FVarId) (reason : OwnReason) : BuildM Unit := do
  if reason.isForced || !(← read).params.annotatedBorrows.contains dst then
    modify fun state =>
      { state with edges := state.edges.alter src fun old => some (dst :: old.getD []) }

private def markArgs (args : Array (Arg .impure)) (reason : OwnReason) : BuildM Unit :=
  args.forM fun arg => arg.forFVarM (seed · reason)

private def markPackedArgs (args : Array (Arg .impure)) (result : FVarId) : BuildM Unit := do
  let scope := (← read).inScope
  args.forM fun arg => arg.forFVarM fun x => do
    if scope.contains x then seed x (.constructorArg result)

private def passArgs (args : Array (Arg .impure)) (params : Array (Param .impure))
    (isLocal : Bool) (reason : OwnReason) : BuildM Unit := do
  for h : i in 0...args.size do
    let p := params[i]!
    unless p.type.isScalar do
      args[i].forFVarM fun x => do
        if !p.borrow then
          seed x reason
        else if isLocal then
          edge p.fvarId x reason

private def ownParams (args : Array (Arg .impure)) (params : Array (Param .impure))
    (reason : OwnReason) : BuildM Unit := do
  for h : i in 0...args.size do
    let p := params[i]!
    args[i].forFVarM fun x => edge x p.fvarId reason

private def projection (args : Array (Arg .impure)) (idx : Nat) (result : FVarId) :
    BuildM Unit := do
  args[idx]!.forFVarM fun x => edge x result (.forwardProjectionProp result)

private def letValue (result : FVarId) (value : LetValue .impure) : BuildM Unit := do
  match value with
  | .reset _ x => seed result (.resetReuse result); seed x (.resetReuse result)
  | .reuse x _ _ args =>
    seed result (.resetReuse result)
    seed x (.resetReuse result)
    markPackedArgs args result
  | .oproj _ x _ =>
    edge x result (.forwardProjectionProp result)
    edge result x (.backwardProjectionProp result)
  | .fap ``Array.getInternal args => projection args 1 result
  | .fap ``Array.get!Internal args => projection args 1 result; projection args 2 result
  | .fap ``Array.uget args => projection args 1 result
  | .fap f args =>
    if !args.isEmpty then
      seed result (.functionCallResult result)
      if let some localParams := (← read).params.map[ParamMap.Key.decl f]? then
        passArgs args localParams true (.functionCallArg result)
      else
        let some sig ← getImpureSignature? f | throwError "Failed to find LCNF signature for {f}"
        passArgs args sig.params false (.functionCallArg result)
  | .ctor info args =>
    unless info.isScalar do
      seed result (.constructorResult result)
      markPackedArgs args result
  | .fvar x args =>
    seed result (.functionCallResult result)
    seed x (.fvarCall result)
    markArgs args (.fvarCall result)
  | .pap _ args =>
    seed result (.functionCallResult result)
    markArgs args (.partialApplication result)
  | _ => pure ()

private def inParams (params : Array (Param .impure)) (f : BuildM α) : BuildM α :=
  withReader (fun ctx => { ctx with
    inScope := params.foldl (fun scope p => scope.insert p.fvarId) ctx.inScope }) f

private partial def code (body : Code .impure) : BuildM Unit := do
  match body with
  | .jp jp next =>
    inParams jp.params (code jp.value)
    code next
  | .let decl next =>
    code next
    letValue decl.fvarId decl.value
    if let (.fap f args, .return result) := (decl.value, next) then
      let ctx ← read
      if f == ctx.decl && result == decl.fvarId then
        ownParams args ctx.params.map[ParamMap.Key.decl f]! (.tailCallPreservation f)
  | .jmp jp args =>
    let ctx ← read
    let params := ctx.params.map[ParamMap.Key.jp ctx.decl jp]!
    passArgs args params true (.jpArgPropagation jp)
    ownParams args params (.jpTailCallPreservation jp)
  | .cases cs => cs.alts.forM (·.forCodeM code)
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ => code next
  | .return .. | .unreach .. => pure ()
  | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!

/-- Solve the same ownership constraints with a worklist of newly owned variables. -/
private def infer (decls : Array (Decl .impure)) : CompilerM ParamMap := do
  let params ← mkInitParamMap decls
  let build : BuildM Unit := do
    for (_, ps) in params.map do
      for p in ps do
        if !p.borrow && p.type.isPossibleRef then seed p.fvarId .ownedAnnotation
    for decl in decls do
      if let .code body := decl.value then
        withReader (fun ctx => { ctx with decl := decl.name }) <|
          inParams decl.params (code body)
  let (_, constraints) ← build.run { params } |>.run {}
  let mut seen := constraints.owners
  let mut queue := constraints.queue
  let mut pos := 0
  while pos < queue.size do
    let x := queue[pos]!
    pos := pos + 1
    for y in constraints.edges.getD x [] do
      if !seen.contains y then
        seen := seen.insert y
        queue := queue.push y
  let mut out := params
  for (key, ps) in params.map do
    out := out.insert key (ps.map fun p =>
      if p.borrow && seen.contains p.fvarId then { p with borrow := false } else p)
  return out

end Leap.BorrowWorklist

namespace Leap.BranchWorklist

open Lean Lean.Compiler.LCNF Lean.Compiler.LCNF.UnreachableBranches

/-- Revisit a declaration only when an earlier analysis was invalidated by a
callee's summary. Picking the smallest index preserves the widening order of
the compiler's repeated scans of the size-sorted declarations. -/
def infer : InterpM Unit := do
  let ctx ← read
  let mut callers : Array (Array Nat) := ctx.decls.map fun _ => #[]
  let mut indices : NameMap Nat := {}
  for h : i in 0...ctx.decls.size do
    let name := ctx.decls[i].name
    unless indices.contains name do
      indices := indices.insert name i
  let mut dirty : Std.TreeSet Nat := {}
  for h : i in 0...ctx.decls.size do
    let decl := ctx.decls[i]
    if !decl.safe then
      continue
    dirty := dirty.insert i
    if let .code code := decl.value then
      for dependency in collectUsedDecls code do
        if let some callee := indices.find? dependency then
          callers := callers.modify callee (·.push i)
  while !dirty.isEmpty do
    let i := dirty.min!
    dirty := dirty.erase i
    let current ← getFunVal i
    let decl := ctx.decls[i]!
    withReader (fun ctx => { ctx with currFnIdx := i }) do
      modifyAssignment fun _ => {}
      decl.params.forM fun p => updateVarAssignment p.fvarId .top
      match decl.value with
      | .code code => interpCode code
      | .extern .. => updateCurrFnSummary .top
    let updated ← getFunVal i
    if updated != current then
      dirty := dirty.insertMany callers[i]!
      -- A constructor summary can still change when its returns are replayed. Top absorbs every return.
      if updated != .top then
        dirty := dirty.insert i

end Leap.BranchWorklist

namespace Leap

open Lean Lean.Compiler.LCNF

/-- The tracing mode uses the compiler's step-by-step report. -/
private def solveBorrowConstraints (decls : Array (Decl .impure)) : CompilerM (Option ParamMap) := do
  if ← isTracingEnabledFor `Compiler.inferBorrow then
    return none
  return some (← BorrowWorklist.infer decls)

/-- The tracing mode uses the compiler's step-by-step report. -/
def solveBranchAssignments (_iterations : Nat) : UnreachableBranches.InterpM (Option Unit) := do
  if ← isTracingEnabledFor `Compiler.elimDeadBranches then
    return none
  return some (← BranchWorklist.infer)

end Leap
