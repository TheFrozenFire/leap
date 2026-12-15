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
  | borrowed (site : Nat) (payload : Origin)
  | writeBack (site : Nat) (payload : Origin) (someArm : Option Bool)
  | applied (callback : Origin) (arguments : Array Origin)
  | tuple (constructor : String) (fields : Array Origin)
  | alternatives (values : Array Origin)
  | invoked (position : Nat)
  | produced (operation : String)
  deriving BEq, Inhabited

private partial def Origin.toJson : Origin → Json
  | .input i => .arr #[.str "input", Lean.toJson i]
  | .field root i ctor => .arr #[.str "field", root.toJson, Lean.toJson i, Lean.toJson ctor]
  | .dead => .arr #[.str "dead"]
  | .borrowed _ payload => .arr #[.str "alternatives", .arr #[
      (.tuple "Option.some" #[payload] : Origin).toJson, (.tuple "Option.none" #[] : Origin).toJson]]
  | .writeBack .. => .arr #[.str "produced", .str "exclusive borrow write-back function"]
  | .applied callback args => .arr #[.str "applied", callback.toJson, .arr (args.map Origin.toJson)]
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
  | .borrowed _ payload =>
    if expected == some "Option.some" && i == 0 then payload
    else .produced "unselected exclusive borrow payload"
  | .tuple ctor fields =>
    if expected.any (· != ctor) then .dead
    else fields[i]?.getD (.produced "invalid tuple projection")
  | .alternatives values => .join (values.map (project · i expected))
  | _ => .field value i expected

private partial def Origin.forConstructor (value : Origin) (expected : String) : Origin :=
  match value with
  | .tuple ctor _ => if ctor == expected then value else .dead
  | .borrowed _ payload =>
    if expected == "Option.some" then .tuple "Option.some" #[payload] else .tuple "Option.none" #[]
  | .alternatives values => .join (values.map (forConstructor · expected))
  | _ => value

-- A legal reply constrains the callback in the selected arm only.
private partial def Origin.selectBorrow (root : Origin) (site : Nat) (someArm : Bool) : Origin :=
  match root with
  | .writeBack id payload none =>
    if id == site then .writeBack id payload (some someArm) else root
  | .field root i tag => .field (selectBorrow root site someArm) i tag
  | .tuple ctor fields => .tuple ctor (fields.map (selectBorrow · site someArm))
  | .alternatives values => .join (values.map (selectBorrow · site someArm))
  | _ => root

private def Origin.apply (f : Origin) (args : Array Origin) : Origin :=
  if args.isEmpty then f
  else if args.size == 1 then
    match f, args[0]! with
    | .writeBack _ a (some false), .tuple "Option.none" _ => a
    | .writeBack _ _ (some true), .tuple "Option.some" #[a] => a
    | .writeBack .., _ => .produced "exclusive borrow write-back function"
    | _, _ => .applied f args
  else .applied f args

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
    let args := expr.getAppArgs
    match expr.getAppFn with
    | .fvar id =>
      (captures[id]?.getD (.produced "unbound capture")).apply (args.map (origin env captures))
    | .const bodyName _ =>
      if expr.isAppOf ``ite then
        .join #[origin env captures args[3]!, origin env captures args[4]!]
      else if let some projection := env.getProjectionFnInfo? bodyName then
        if let some parent := args[projection.numParams]? then
          ((origin env captures parent).project projection.i).apply
            ((args.extract (projection.numParams + 1) args.size).map (origin env captures))
        else .produced bodyName.toString
      else if let some (.ctorInfo ctor) := env.find? bodyName then
        .tuple bodyName.toString ((args.extract ctor.numParams args.size).map (origin env captures))
      else if expr.isAppOf `Aeneas.Std.alloc.sync.Arc.deref then
        origin env captures expr.appArg!
      else .produced bodyName.toString
    | .proj _ i parent => ((origin env captures parent).project i).apply (args.map (origin env captures))
    | _ => .produced "indirect capture"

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
      if let .borrowed site _ := value then
        branchCaptures := branchCaptures.map fun _ root => root.selectBorrow site (ctor == ``Option.some)
      if let .fvar id := scrutinee then
        branchCaptures := branchCaptures.insert id choice
      let tag := if ind.numCtors == 1 then none else some ctor.toString
      for j in [:fields.size] do
        branchCaptures := branchCaptures.insert fields[j]!.fvarId! (choice.project j tag)
      visit branchCaptures (mkAppN body (args.extract branchEnd args.size))
  return some (.join branches)

-- The compiler's matchers are case splits. Read their elaborated definition
-- when the metavariable reducer leaves the generated matcher application opaque.
private def unfoldMatcher (env : Environment) (value : Expr) : Option Expr := do
  let .const head levels := value.getAppFn | none
  guard (isMatcherCore env head)
  let info ← env.find? head
  let rhs ← info.value?
  return (mkAppN (rhs.instantiateLevelParams info.levelParams levels) value.getAppArgs).headBeta

-- Lifted pure matchers can rebuild or pass through arena-bearing records.
private partial def pureOrigin (env : Environment) (captures : Captures) (value : Expr) : MetaM Origin := do
  let value := value.consumeMData.headBeta
  let args := value.getAppArgs
  if let .letE _ _ rhs body _ := value then
    return ← pureOrigin env captures (body.instantiate1 rhs)
  if let .proj _ i parent := value then
    return (← pureOrigin env captures parent).project i
  if let some head := value.getAppFn.constName? then
    if head == ``ite then
      return .join #[← pureOrigin env captures args[3]!, ← pureOrigin env captures args[4]!]
    if let some branches ← caseOrigins env captures value (pureOrigin env) then
      return branches
    if let some unfolded := unfoldMatcher env value then
      return ← pureOrigin env captures unfolded
    if let some projection := env.getProjectionFnInfo? head then
      if let some parent := args[projection.numParams]? then
        let projected := (← pureOrigin env captures parent).project projection.i
        return projected.apply (← (args.extract (projection.numParams + 1) args.size).mapM (pureOrigin env captures))
    if value.isAppOf `Aeneas.Std.alloc.sync.Arc.deref then
      return ← pureOrigin env captures value.appArg!
    if let some (.ctorInfo ctor) := env.find? head then
      let fields ← (args.extract ctor.numParams args.size).mapM (pureOrigin env captures)
      return .tuple head.toString fields
  return origin env captures value

private partial def lifted (env : Environment) (captures : Captures) (value : Expr) : MetaM Origin := do
  let value := value.consumeMData.headBeta
  let args := value.getAppArgs
  if value.isAppOf `Aeneas.Std.lift || value.isAppOf `Aeneas.Std.Result.ok then
    return ← pureOrigin env captures value.appArg!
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
  if let some unfolded := unfoldMatcher env value then
    return ← lifted env captures unfolded
  if let some head := value.getAppFn.constName? then
    if [`Aeneas.Std.uncurry, `Kernel.nbe.Engine.view,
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
  recursive : Bool

private structure Walk where
  calls : Array Call := #[]
  unresolved : Array String := #[]
  dispatchers : Array String := #[]
  nextLoop : Nat := 0
  nextBorrow : Nat := 0

private structure Loop where
  target : String
  entry : Expr
  capturedArgs : Array Origin

private abbrev Inspect := StateRefT Walk MetaM

private def recordCall (target : String) (values : Array Origin) (recursive := false) : Inspect Origin := do
  modifyGet fun s =>
    (.invoked s.calls.size, { s with calls := s.calls.push ⟨target, values, recursive⟩ })

private def unresolved (label : String) : Inspect Origin := do
  modify fun s => { s with unresolved := s.unresolved.push label }
  return .produced label

private def emit (bodyName : String) (value : Origin) (summary : Walk) : MetaM Unit := do
  let calls := summary.calls.map fun c =>
    Json.arr #[.str c.target, .arr (c.args.map Origin.toJson), toJson c.recursive]
  logInfo m!"TRACE\t{(Json.arr #[.str bodyName, .arr calls, toJson summary.unresolved,
    toJson summary.dispatchers, value.toJson]).compress}"

-- Generated named mutual blocks encode their member family as nested Fin.cases.
private partial def finMembers (family : Expr) : Array Name :=
  let family := family.consumeMData
  if family.isAppOfArity ``Fin.cases 4 then
    let args := family.getAppArgs
    if let some target := args[2]!.consumeMData.constName? then
      #[target] ++ finMembers args[3]!
    else #[]
  else #[]

private def namedMemberCall (family : Name) (entry : Expr) (arg : Origin)
    (recursive := false) : Inspect (Option Origin) := do
  let some code := ((← getEnv).find? family).bind ConstantInfo.value? | return none
  let value ← whnf (mkProj ``Fin 0 entry)
  let some index ← getNatValue? value | return none
  let some target := (finMembers code)[index]? | return none
  modify fun s => { s with dispatchers := s.dispatchers.push family.toString }
  return some (← recordCall target.toString #[arg] recursive)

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
      let siteId ← modifyGet fun state => (state.nextBorrow, { state with nextBorrow := state.nextBorrow + 1 })
      let payload := origin env captures code.appArg!
      return .tuple "Prod.mk" #[.borrowed siteId payload, .writeBack siteId payload none]
    return .produced site
  if head == ``Body.mutual then
    let member := args[4]!
    let entry := args[5]!
    let initial := args[6]!
    let initialOrigin ← pureOrigin env captures initial
    if let some family := member.constName? then
      if family.getString! == "members" then
        if let some result ← namedMemberCall family entry initialOrigin then
          return result
    let number := (← get).nextLoop
    modify fun w => { w with nextLoop := number + 1 }
    let target := owner ++ "#loop" ++ toString number
    if loop.isSome then return ← unresolved "nested mutual body"
    let captured := captures.toArray
    let output ← recordCall target (#[initialOrigin] ++ captured.map Prod.snd)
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
        return ← recordCall current.target (#[← pureOrigin env captures code.appArg!] ++ current.capturedArgs) true
    if let some inputFamily := args[2]!.constName? then
      if inputFamily.toString.startsWith twinPrefix && inputFamily.getString! == "In" then
        if let some result ← namedMemberCall (inputFamily.getPrefix ++ `members) args[4]!
            (← pureOrigin env captures code.appArg!) true then
          return result
    return ← unresolved "recursive member outside the entry"
  if head.toString.startsWith twinPrefix then
    let values ← (args.mapM (pureOrigin env captures) : MetaM (Array Origin))
    return ← recordCall head.toString values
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
  if let some next := unfoldMatcher env code then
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
    if bodyName.getString! == "members" && code.isAppOfArity ``Fin.cases 4 then
      let members := finMembers code
      if members.isEmpty then throwError "expected a finite member family for {bodyName}"
      let inspectFamily : Inspect (Array Origin) :=
        members.mapM fun target => recordCall target.toString #[.input 1]
      let (results, data) ← inspectFamily.run {}
      emit bodyName.toString (.join results) data
    else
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
