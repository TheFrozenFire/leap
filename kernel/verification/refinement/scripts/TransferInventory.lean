import TransferProofs
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean

namespace TransferInventory

private def twinPrefix := "Leap.Host.Twin.Body."
private def sitePrefix := "Leap.Statement.PureSite."

private def isTwin (n : Name) : Bool :=
  n.toString.startsWith twinPrefix

private def isAccessor (n : Name) : Bool :=
  n.toString.startsWith "Leap.Host.Accessors."

private def isTransfer (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Leap.Host.Transfer." && s.endsWith "_src"

private def bodyRoots (env : Environment) : Array Name := Id.run do
  let mut pending := #[`Leap.Statement.pureSessionProgram]
  let mut seen : NameSet := {}
  let mut roots := #[]
  while let some declName := pending.back? do
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    let some content := (env.find? declName).bind ConstantInfo.value? | continue
    for called in content.getUsedConstants do
      let spelling := called.toString
      if isTwin called && !spelling.endsWith ".recovers" then
        roots := roots.push called
      else if spelling.startsWith "Leap.Statement.pure" then
        pending := pending.push called
  return roots

private def emitBodies (env : Environment) : CoreM Unit := do
  let roots := bodyRoots env
  if roots.isEmpty then
    throwError "pureSessionProgram has no Twin entry bodies"
  for root in roots do logInfo m!"ROOT\t{root}"
  let mut pending := roots
  let mut seen : NameSet := {}
  while let some declName := pending.back? do
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    let some info := env.find? declName
      | throwError "missing Twin body: {declName}"
    let some body := ((env.find? (declName ++ `eq_body)).map ConstantInfo.type).orElse
      (fun _ => info.value?)
      | throwError "Twin body has no equation or value: {declName}"
    let used := body.getUsedConstants
    let deps := used.filter fun dep => dep != declName && isTwin dep
    let sites := used.filter fun dep => dep.toString.startsWith sitePrefix
    if sites.isEmpty &&
        (used.contains `Leap.Host.Occurrence.Body.read || used.contains `Leap.Host.Occurrence.MBody.read) then
      throwError "unidentified host site in {declName}"
    let recursive := used.contains `Leap.Host.Occurrence.MBody.call
    logInfo m!"BODY\t{declName}\t{recursive}\t{words sites}\t{words deps}"
    pending := pending ++ deps
where
  words (names : Array Name) : String := String.intercalate " " (names.toList.map Name.toString)

-- The suffix on a specialized Twin body is absent from the source declaration.
private def originalSource (env : Environment) (body : Name) : Option Name := Id.run do
  let mut candidate := (body.toString.drop twinPrefix.length).toString.toName
  while !candidate.isAnonymous do
    if env.contains candidate then return some candidate
    candidate := candidate.getPrefix
  return none

-- A forwarding alias introduces no new source instantiation. The referenced body may occur only in a lemma.
private def emitAliases (env : Environment) : CoreM Unit := do
  for (declName, info) in env.constants.toList do
    if !isTwin declName then continue
    let some value := info.value? | continue
    let some target := value.constName? | continue
    if isTwin target && target != declName then
      let some source := originalSource env declName | continue
      if originalSource env target == some source then
        logInfo m!"ALIAS\t{declName}\t{target}"

-- The arguments of a generic accessor may select among several generated body instantiations.
private def bodiesIn (env : Environment) (code : Expr) : Array Name := Id.run do
  let mut pending := code.getUsedConstants
  let mut seen : NameSet := {}
  let mut bodies := #[]
  while let some declName := pending.back? do
    pending := pending.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    if isTwin declName then
      bodies := bodies.push declName
    else if isAccessor declName || declName.toString.startsWith "Leap.Host.Transfer." then
      if let some (.defnInfo definition) := env.find? declName then
        pending := pending ++ definition.value.getUsedConstants
  return bodies

private partial def sourceEquations (type : Expr) : Array (Name × Expr) :=
  if type.isAppOfArity ``And 2 then
    sourceEquations (type.getArg! 0) ++ sourceEquations (type.getArg! 1)
  else
    match type.eq? with
    | some (_, lhs, rhs) =>
      if rhs.isAppOf `Aeneas.Std.Result.ok then
        (lhs.getAppFn.constName?.map fun n => (n, rhs.appArg!)).toArray
      else #[]
    | none => #[]

-- A flat map premise may ask for the base invariant only in the inhabited flat branch.
private partial def arenaPremise (type : Expr) : Bool :=
  if type.isForall then arenaPremise type.bindingBody!
  else if type.isAppOfArity ``And 2 then
    arenaPremise (type.getArg! 0) && arenaPremise (type.getArg! 1)
  else
    type.isAppOf `Leap.Refinement.Terms.ArenaWF || type.isAppOf `Leap.Refinement.Terms.FlatBaseOK

private def proofShape (env : Environment) (type : Expr) :
    MetaM (Array Name × Array Name × Bool) :=
  Meta.forallTelescope type fun binders conclusion => do
    let equations := sourceEquations conclusion
    if equations.isEmpty then return (#[], #[], false)
    let mut bodies := #[]
    let mut sources := #[]
    let mut runCursors := #[]
    let mut legalCursors := #[]
    let mut extraPremise := false
    for binder in binders do
      let domain ← Meta.inferType binder
      if let some (_, lhs, rhs) := domain.eq? then
        if lhs.isAppOf `Leap.Host.Occurrence.Body.eval &&
            rhs.isAppOf `Aeneas.Std.Result.ok && rhs.appArg!.isAppOfArity ``Prod.mk 4 then
          let code := lhs.getArg! (lhs.getAppNumArgs - 3)
          let returned := rhs.appArg!.getArg! 2
          let matching := equations.filter fun (_, r) => returned == r
          if !matching.isEmpty then
            bodies := bodies ++ bodiesIn env code
            sources := sources ++ matching.map Prod.fst
            runCursors := runCursors.push lhs.appArg!
            continue
      if domain.isAppOf `Leap.Host.AllReplies &&
          domain.getUsedConstants.contains `Leap.Host.PureRun.LegalReply then
        legalCursors := legalCursors.push domain.appArg!
      else if (← Meta.isProp domain) && !arenaPremise domain then
        extraPremise := true
    let covers := !extraPremise && runCursors.size == 1 && runCursors.all legalCursors.contains
    return (sources, bodies, covers)

private def emitProofs (env : Environment) : MetaM Unit := do
  for (declName, info) in env.constants.toList do
    if !isTransfer declName && !isAccessor declName then continue
    let .thmInfo theoremInfo := info | continue
    let (sources, bodies, covers) ← proofShape env theoremInfo.type
    if bodies.isEmpty then continue
    let axioms ← collectAxioms declName
    let kind := if isAccessor declName then "accessor" else "transfer"
    let status := if axioms.contains `sorryAx then "sorry" else if covers then "clean" else "conditional"
    let names := String.intercalate " " (sources.toList.map Name.toString)
    let codes := String.intercalate " " (bodies.toList.map Name.toString)
    logInfo m!"PROOF\t{declName}\t{kind}\t{status}\t{names}\t{codes}"

end TransferInventory

-- The Python driver classifies sites, deduplicates instances, and checks coverage.
run_cmd do
  let env ← getEnv
  Elab.Command.liftCoreM (TransferInventory.emitBodies env)
  Elab.Command.liftCoreM (TransferInventory.emitAliases env)
  Elab.Command.liftTermElabM (TransferInventory.emitProofs env)
