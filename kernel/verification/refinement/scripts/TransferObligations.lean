import TransferProofs
import Lean

open Lean Meta
open Leap.Host.Occurrence

namespace TransferObligations

private def twinPrefix := "Leap.Host.Twin.Body."

private inductive Origin where
  | input (position : Nat)
  | field (parent : Origin) (position : Nat) (constructor : Option String)
  | dead
  | tuple (constructor : String) (fields : Array Origin)
  | alternatives (values : Array Origin)
  | invoked (position : Nat)
  | produced (operation : String)
  deriving BEq, Inhabited

private partial def Origin.toJson : Origin → Json
  | .input i => .arr #[.str "input", Lean.toJson i]
  | .field root i ctor => .arr #[.str "field", root.toJson, Lean.toJson i, Lean.toJson ctor]
  | .dead => .arr #[.str "dead"]
  | .tuple ctor fields => .arr #[.str "tuple", .str ctor, .arr (fields.map Origin.toJson)]
  | .alternatives values => .arr #[.str "alternatives", .arr (values.map Origin.toJson)]
  | .invoked position => .arr #[.str "invoked", Lean.toJson position]
  | .produced bodyName => .arr #[.str "produced", .str bodyName]

private def Origin.join (values : Array Origin) : Origin :=
  let values := values.foldl (fun acc value =>
    let more := match value with | .alternatives vs => vs | .dead => #[] | _ => #[value]
    more.foldl (fun acc v => if acc.contains v then acc else acc.push v) acc) #[]
  if values.isEmpty then .dead else if values.size == 1 then values[0]! else .alternatives values

private partial def Origin.project (value : Origin) (i : Nat)
    (expected : Option String := none) : Origin :=
  match value with
  | .dead => .dead
  | .tuple ctor fields =>
    if expected.any (· != ctor) then .dead
    else fields[i]?.getD (.produced "invalid tuple projection")
  | .alternatives values => .join (values.map (project · i expected))
  | _ => .field value i expected

private partial def Origin.forConstructor (value : Origin) (expected : String) : Origin :=
  match value with
  | .tuple ctor _ => if ctor == expected then value else .dead
  | .alternatives values => .join (values.map (forConstructor · expected))
  | _ => value

private abbrev Captures := Std.HashMap FVarId Origin

private def operation (value : Expr) : String :=
  value.getAppFn.constName?.map Name.toString |>.getD "opaque value"

-- Projections through reconstructed records and captured tuples resolve to the original field.
private partial def origin (env : Environment) (captures : Captures) (value : Expr) : Origin :=
  match value.headBeta with
  | .fvar id => captures[id]?.getD (.produced "unbound capture")
  | .letE _ _ bound body _ => origin env captures (body.instantiate1 bound)
  | .mdata _ inner => origin env captures inner
  | .proj _ i parent => (origin env captures parent).project i
  | expr =>
    match expr.getAppFn.constName? with
    | none => .produced "indirect capture"
    | some bodyName =>
      let args := expr.getAppArgs
      if expr.isAppOf ``ite then
        .join #[origin env captures args[3]!, origin env captures args[4]!]
      else if let some projection := env.getProjectionFnInfo? bodyName then
        if let some parent := args[projection.numParams]? then
          (origin env captures parent).project projection.i
        else .produced bodyName.toString
      else if let some (.ctorInfo ctor) := env.find? bodyName then
        .tuple bodyName.toString ((args.extract ctor.numParams args.size).map (origin env captures))
      else if expr.isAppOf `Aeneas.Std.alloc.sync.Arc.deref then
        origin env captures expr.appArg!
      else .produced bodyName.toString

private def caseOrigins (env : Environment) (captures : Captures) (code : Expr)
    (visit : Captures → Expr → MetaM Origin) : MetaM (Option Origin) := do
  let some head := code.getAppFn.constName? | return none
  unless isCasesOnRecursor env head do return none
  let .inductInfo ind ← getConstInfo head.getPrefix | return none
  unless ind.numIndices == 0 do return none
  let args := code.getAppArgs
  let major := ind.numParams + 1
  let branchEnd := major + 1 + ind.numCtors
  unless args.size >= branchEnd do return none
  let scrutinee := args[major]!
  let value := origin env captures scrutinee
  let branches ← ind.ctors.toArray.mapIdxM fun i ctor => do
    let choice := value.forConstructor ctor.toString
    if choice == .dead then return .dead
    lambdaTelescope args[major + 1 + i]! fun fields body => do
      let mut branchCaptures := captures
      if let .fvar id := scrutinee then
        branchCaptures := branchCaptures.insert id choice
      let tag := if ind.numCtors == 1 then none else some ctor.toString
      for j in [:fields.size] do
        branchCaptures := branchCaptures.insert fields[j]!.fvarId! (choice.project j tag)
      visit branchCaptures (mkAppN body (args.extract branchEnd args.size))
  return some (.join branches)

private partial def lifted (env : Environment) (captures : Captures) (value : Expr) : MetaM Origin := do
  let value := value.headBeta
  let args := value.getAppArgs
  if value.isAppOf `Aeneas.Std.lift || value.isAppOf `Aeneas.Std.Result.ok then
    return origin env captures value.appArg!
  if value.isAppOf `Aeneas.Std.Result.fail || value.isAppOf `Aeneas.Std.Result.div then
    return .dead
  if value.isAppOf `Aeneas.Std.bind then
    let result ← lifted env captures args[args.size - 2]!
    if result == .dead then return .dead
    let continuation := value.appArg!
    let type ← inferType continuation
    return ← withLocalDeclD `result type.bindingDomain! fun var =>
      lifted env (captures.insert var.fvarId! result) (mkApp continuation var)
  if value.isAppOf `core.option.Option.as_ref then
    return origin env captures value.appArg!
  if value.isAppOf ``ite then
    return .join #[← lifted env captures args[3]!, ← lifted env captures args[4]!]
  if value.isAppOf ``dite then
    let branches ← #[args[3]!, args[4]!].mapM fun branch =>
      lambdaTelescope branch fun _ body => lifted env captures body
    return .join branches
  if let some branches ← caseOrigins env captures value (lifted env) then
    return branches
  if let some head := value.getAppFn.constName? then
    if isMatcherCore env head || [`Aeneas.Std.uncurry, `Kernel.nbe.Engine.view,
        `Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
        `Kernel.env.Environment.impl.decls].contains head then
      if let some unfolded ← unfoldDefinition? value then
        return ← lifted env captures unfolded
  let reduced ← whnfR value
  if reduced != value then return ← lifted env captures reduced
  return .produced (operation value)

private structure Call where
  target : String
  args : Array Origin

private structure Walk where
  calls : Array Call := #[]
  unresolved : Array String := #[]
  nextLoop : Nat := 0

private structure Loop where
  target : String
  entry : Expr
  capturedArgs : Array Origin

private abbrev Inspect := StateRefT Walk MetaM

private def recordCall (target : String) (values : Array Origin) : Inspect Origin := do
  modifyGet fun s =>
    (.invoked s.calls.size, { s with calls := s.calls.push ⟨target, values⟩ })

private def unresolved (label : String) : Inspect Origin := do
  modify fun s => { s with unresolved := s.unresolved.push label }
  return .produced label

private def emit (bodyName : String) (value : Origin) (summary : Walk) : MetaM Unit := do
  let calls := summary.calls.map fun c =>
    Json.arr #[.str c.target, .arr (c.args.map Origin.toJson)]
  logInfo m!"TRACE\t{(Json.arr #[.str bodyName, .arr calls, toJson summary.unresolved, value.toJson]).compress}"

-- Recursive members use their own symbolic input, so demands can flow back through updates to the next iteration.
private partial def inspect (owner : String) (captures : Captures) (loop : Option Loop)
    (code : Expr) : Inspect Origin := do
  let code := code.headBeta
  match code with
  | .letE _ _ value body _ => return ← inspect owner captures loop (body.instantiate1 value)
  | .mdata _ body => return ← inspect owner captures loop body
  | _ => pure ()
  let some head := code.getAppFn.constName? | return ← unresolved "indirect body"
  let env ← getEnv
  let args := code.getAppArgs
  if head == ``Body.lift || head == ``MBody.lift then
    return ← lifted env captures code.appArg!
  if head == ``Body.bind || head == ``MBody.bind then
    let first ← inspect owner captures loop args[args.size - 2]!
    if first == .dead then return .dead
    return ← withLocalDeclD `result args[args.size - 4]! fun result =>
      inspect owner (captures.insert result.fvarId! first) loop (mkApp code.appArg! result)
  if head == ``MBody.ofBody then return ← inspect owner captures loop code.appArg!
  if head == ``Body.read || head == ``MBody.read then
    let site := operation args[args.size - 2]!
    if site == "Leap.Statement.PureSite.arcGetMut" then
      let payload := origin env captures code.appArg!
      return .tuple "Prod.mk" #[.join #[.tuple "Option.none" #[], .tuple "Option.some" #[payload]],
        .produced "exclusive borrow write-back function"]
    return .produced site
  if head == ``Body.mutual then
    let member := args[4]!
    let entry := args[5]!
    let initial := args[6]!
    let number := (← get).nextLoop
    modify fun w => { w with nextLoop := number + 1 }
    let target := owner ++ "#loop" ++ toString number
    if loop.isSome then return ← unresolved "nested mutual body"
    let captured := captures.toArray
    let output ← recordCall target (#[origin env captures initial] ++ captured.map Prod.snd)
    let mut memberCaptures : Captures := {}
    let mut capturedArgs := #[]
    for i in [:captured.size] do
      let arg := Origin.input (i + 1)
      memberCaptures := memberCaptures.insert captured[i]!.1 arg
      capturedArgs := capturedArgs.push arg
    let (result, summary) ← (withLocalDeclD `state (← inferType initial) fun state =>
      inspect target (memberCaptures.insert state.fvarId! (.input 0)) (some ⟨target, entry, capturedArgs⟩)
        (mkApp2 member entry state)).run {}
    emit target result summary
    return output
  if head == ``MBody.call then
    if let some current := loop then
      if ← isDefEq current.entry args[4]! then
        return ← recordCall current.target (#[origin env captures code.appArg!] ++ current.capturedArgs)
    return ← unresolved "recursive member outside the entry"
  if head.toString.startsWith twinPrefix then
    return ← recordCall head.toString (args.map (origin env captures))
  if head == ``ite then
    return .join #[← inspect owner captures loop args[3]!, ← inspect owner captures loop args[4]!]
  if head == ``dite then
    let branches ← #[args[3]!, args[4]!].mapM fun branch =>
      lambdaTelescope branch fun _ body => inspect owner captures loop body
    return .join branches
  if isCasesOnRecursor env head then
    let result ← (show Inspect (Option Origin) from fun state =>
      caseOrigins env captures code (fun captured body => inspect owner captured loop body state))
    if let some branches := result then return branches
  if isMatcherCore env head then
    if let some next ← unfoldDefinition? code then
      return ← inspect owner captures loop next
  if let some next ← withTransparency .reducible (unfoldDefinition? code) then
    return ← inspect owner captures loop next
  unresolved head.toString

private def trace (bodyName : Name) (parameters : Array Expr) (code : Expr) : MetaM Unit := do
  let mut captures := {}
  for i in [:parameters.size] do
    captures := captures.insert parameters[i]!.fvarId! (Origin.input i)
  let (result, data) ← (inspect bodyName.toString captures none code).run {}
  emit bodyName.toString result data

private def inspectBody (bodyName : Name) : MetaM Unit := do
  let env ← getEnv
  if let some eq := env.find? (bodyName ++ `eq_body) then
    forallTelescope eq.type fun parameters equation => do
      let some (_, _, code) := equation.eq? | throwError "expected a body equality for {bodyName}"
      trace bodyName parameters code
  else if let some code := (env.find? bodyName).bind ConstantInfo.value? then
    lambdaTelescope code (trace bodyName)
  else
    throwError "expected a generated body for {bodyName}"

end TransferObligations

run_cmd do
  let some path ← IO.getEnv "LEAP_TRANSFER_OBLIGATION_INPUT"
    | throwError "transfer_obligations.py supplies the list of Twin bodies"
  let names := (← IO.FS.readFile path).splitOn "\n"
  Elab.Command.liftTermElabM do
    for bodyName in names do
      unless bodyName.isEmpty do TransferObligations.inspectBody bodyName.toName
