import Lean.Util.CollectAxioms

open Lean Meta

namespace RunContracts

private def twinPrefix := "Leap.Host.Twin.Body."

private partial def familyMembers (code : Expr) : Array Name :=
  let code := code.consumeMData
  if code.isAppOfArity ``Fin.cases 4 then
    let args := code.getAppArgs
    if let some declName := args[2]!.consumeMData.constName? then
      #[declName] ++ familyMembers args[3]!
    else #[]
  else #[]

private def indexedMembers (family index : Expr) : MetaM (Array Name) := do
  let some declName := family.constName? | return #[]
  unless declName.toString.startsWith twinPrefix && declName.getString! == "members" do return #[]
  let some value := ((← getEnv).find? declName).bind ConstantInfo.value? | return #[]
  let members := familyMembers value
  let value ← whnf (mkProj ``Fin 0 index)
  if let some i ← getNatValue? value then
    return (members[i]?).toArray
  -- A group statement can quantify over the index. The mapping review
  -- establishes that its hypotheses select the mapped member.
  if index.isFVar then return members
  return #[]

private partial def bodiesOf (fuel : Nat) (body : Expr) : MetaM (Array (Name × String × Option Name)) := do
  if fuel == 0 then return #[]
  let body := body.consumeMData.headBeta
  if let .letE _ _ value body _ := body then
    return ← bodiesOf (fuel - 1) (body.instantiate1 value)
  let head := body.getAppFn.constName?.getD .anonymous
  let args := body.getAppArgs
  if head.toString.startsWith twinPrefix then return #[(head, "direct", none)]
  if head == `Leap.Host.Occurrence.Body.mutual && args.size == 7 then
    return (← indexedMembers args[4]! args[5]!).map (·, "indexed", args[4]!.constName?)
  if head == `Leap.Host.Occurrence.MBody.ofBody then
    return ← bodiesOf (fuel - 1) body.appArg!
  if head == `Leap.Host.Occurrence.Body.bind || head == `Leap.Host.Occurrence.MBody.bind then
    return #[]
  if let some next ← unfoldDefinition? body then
    return ← bodiesOf (fuel - 1) next
  return #[]

private partial def returningBody (fuel : Nat) (run : Expr) : MetaM (Array (Name × String × Option Name)) := do
  if fuel == 0 then return #[]
  let run := run.consumeMData.headBeta
  if let .letE _ _ value body _ := run then
    return ← returningBody (fuel - 1) (body.instantiate1 value)
  let head := run.getAppFn.constName?.getD .anonymous
  let args := run.getAppArgs
  let bodyPosition :=
    if head == `Leap.Host.Occurrence.Body.eval then some 2
    else if head == `Leap.Host.PureRun.bodyAt then some 1
    else if head == `Leap.Host.Occurrence.MBody.evalWith then some 6
    else none
  if let some position := bodyPosition then
    let some body := args[position]? | return #[]
    return ← bodiesOf 16 body
  if head == `Aeneas.Std.bind || head == `Leap.Host.bindCore then return #[]
  if let some next ← unfoldDefinition? run then
    return ← returningBody (fuel - 1) next
  return #[]

private partial def fromPremise (fuel : Nat) (premise : Expr) : MetaM (Array (Name × String × Option Name)) := do
  if fuel == 0 then return #[]
  let premise := premise.consumeMData.headBeta
  if let .letE _ _ value body _ := premise then
    return ← fromPremise (fuel - 1) (body.instantiate1 value)
  if let some (_, lhs, rhs) := premise.eq? then
    if rhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody 16 lhs
    if lhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody 16 rhs
    return #[]
  if premise.isAppOfArity ``And 2 then
    return (← fromPremise (fuel - 1) (premise.getArg! 0)) ++
      (← fromPremise (fuel - 1) (premise.getArg! 1))
  if let some unfolded ← unfoldDefinition? premise then
    -- A named run wrapper can reduce to an equality. Do not mine invariant
    -- predicates for nested runs by unfolding their conjunctions.
    unless unfolded.isAppOf ``And do return ← fromPremise (fuel - 1) unfolded
  return #[]

private def emitDeclaration (env : Environment) (declName : Name) : MetaM Unit := do
  let some info := env.find? declName
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "missing", .arr #[], .arr #[]]).compress}"
      return
  let .thmInfo thm := info
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "not-theorem", .arr #[], .arr #[]]).compress}"
      return
  let axioms ← collectAxioms declName
  let runs ← forallTelescope thm.type fun premises _ => do
    let runs ← premises.mapM fun premise => do fromPremise 12 (← inferType premise)
    return runs.flatten
  let runs := runs.map fun (body, mode, family) =>
    Json.arr #[.str body.toString, .str mode, .str ((family.map Name.toString).getD "")]
  let status := if axioms.contains `sorryAx then "open" else "checked"
  logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str status, toJson (axioms.map Name.toString), .arr runs]).compress}"

end RunContracts

run_cmd do
  let some path ← IO.getEnv "LEAP_RUN_CONTRACT_DECLARATIONS"
    | throwError "The mapping tool supplies the reviewed declaration names"
  let names := (← IO.FS.readFile path).splitOn "\n"
  let env ← getEnv
  Elab.Command.liftTermElabM do
    for declName in names do
      unless declName.isEmpty do RunContracts.emitDeclaration env declName.toName
