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

private partial def resolveAlias (env : Environment) (fuel : Nat) (declName : Name) : Name :=
  if fuel == 0 || !declName.toString.startsWith twinPrefix then declName
  else
    match (env.find? declName).bind ConstantInfo.value? with
    | some value =>
      match value.constName? with
      | some target =>
        if target.toString.startsWith twinPrefix && target != declName then
          resolveAlias env (fuel - 1) target
        else declName
      | none => declName
    | none => declName

private partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData.headBeta with
  | .letE _ _ value body _ => stripLets (body.instantiate1 value)
  | expr => expr

private partial def collectArgFVars (topBinders : FVarIdSet) (seen : FVarIdSet) (e : Expr) :
    Option FVarIdSet :=
  let e := stripLets e
  match e with
  | .fvar id =>
    if topBinders.contains id && !seen.contains id then some (seen.insert id) else none
  | _ =>
    if e.isAppOfArity ``Unit.unit 0 then
      some seen
    else if e.isAppOfArity ``Prod.mk 4 then
      match collectArgFVars topBinders seen (e.getArg! 2) with
      | some seen' => collectArgFVars topBinders seen' (e.getArg! 3)
      | none => none
    else
      none

private def stdListAppendArgs? (ent : Expr) : MetaM (Option (Expr × Expr)) := do
  if ent.isAppOfArity ``List.append 3 then
    return some (ent.getArg! 1, ent.getArg! 2)
  if ent.isAppOfArity ``HAppend.hAppend 6 then
    let used := ent.getArg! 4
    let rem' := ent.getArg! 5
    try
      let std ← mkAppM ``List.append #[used, rem']
      if ← withTransparency .instances (isDefEq ent std) then
        return some (used, rem')
    catch _ =>
      return none
  return none

private def collectCursorFVars (topBinders : FVarIdSet) (seen : FVarIdSet)
    (entryCursor : Expr) (remCursor? : Option Expr) (allowPrefixAppend : Bool) :
    MetaM (Option FVarIdSet) := do
  let ent := stripLets entryCursor
  match remCursor? with
  | none =>
    match ent with
    | .fvar qId =>
      return if topBinders.contains qId && !seen.contains qId then some (seen.insert qId) else none
    | _ => return none
  | some remCursor =>
    let rem := stripLets remCursor
    match rem with
    | .fvar remId =>
      if !topBinders.contains remId || seen.contains remId then return none
      let seen1 := seen.insert remId
      match ent with
      | .fvar qId =>
        return if topBinders.contains qId && !seen1.contains qId then some (seen1.insert qId) else none
      | _ =>
        if !allowPrefixAppend then return none
        match ← stdListAppendArgs? ent with
        | some (used, rem') =>
          if stripLets rem' == rem then
            match stripLets used with
            | .fvar uId =>
              return if topBinders.contains uId && !seen1.contains uId then some (seen1.insert uId) else none
            | _ => return none
          else return none
        | none => return none
    | _ => return none

private def isUnrestrictedArgs (topBinders : FVarIdSet) (args : Array Expr)
    (returned entryCursor : Expr) (remCursor? : Option Expr) (frameOk allowPrefixAppend : Bool) :
    MetaM Bool := do
  if !frameOk then return false
  let mut seen : FVarIdSet := {}
  for a in args do
    let some seen' := collectArgFVars topBinders seen a | return false
    seen := seen'
  let some seen' := collectArgFVars topBinders seen returned | return false
  return (← collectCursorFVars topBinders seen' entryCursor remCursor? allowPrefixAppend).isSome

private def classifySplit (topBinders : FVarIdSet) (args : Array Expr)
    (returned entryCursor : Expr) (remCursor? : Option Expr) (frameOk allowPrefixAppend : Bool) :
    MetaM (String × Json) := do
  if !frameOk then
    return ("restricted", Json.null)
  if ← isUnrestrictedArgs topBinders args returned entryCursor remCursor? frameOk allowPrefixAppend then
    return ("unrestricted", Json.null)
  let some retSeen := collectArgFVars topBinders {} returned
    | return ("restricted", Json.null)
  let some retAndCurSeen ← collectCursorFVars topBinders retSeen entryCursor remCursor? allowPrefixAppend
    | return ("restricted", Json.null)
  let mut badPositions := #[]
  for i in [:args.size] do
    if (collectArgFVars topBinders {} args[i]!).isNone then
      badPositions := badPositions.push i
  if badPositions.size != 1 then
    return ("restricted", Json.null)
  let pos := badPositions[0]!
  let arg := stripLets args[pos]!
  let some ctorName := arg.getAppFn.constName? | return ("restricted", Json.null)
  let env ← getEnv
  let some (.ctorInfo ci) := env.find? ctorName | return ("restricted", Json.null)
  if ci.induct == ``Unit || ci.induct == ``Prod then
    return ("restricted", Json.null)
  let some (.inductInfo indVal) := env.find? ci.induct | return ("restricted", Json.null)
  if indVal.ctors.length < 2 then
    return ("restricted", Json.null)
  let ctorArgs := arg.getAppArgs
  if ctorArgs.size != ci.numParams + ci.numFields then
    return ("restricted", Json.null)
  let mut seen := retAndCurSeen
  for i in [:args.size] do
    if i == pos then continue
    let some seen' := collectArgFVars topBinders seen args[i]!
      | return ("restricted", Json.null)
    seen := seen'
  for k in [:ci.numFields] do
    let some seen' := collectArgFVars topBinders seen ctorArgs[ci.numParams + k]!
      | return ("restricted", Json.null)
    seen := seen'
  let splitJson := Json.mkObj [
    ("pos", toJson pos),
    ("inductive", toJson ci.induct.toString),
    ("ctor", toJson ctorName.toString),
    ("all_ctors", toJson (indVal.ctors.map Name.toString))
  ]
  return ("split", splitJson)

private def isEntryFrame (entryConst : Name) (body frame : Expr) : MetaM Bool := do
  let frame := stripLets frame
  if !frame.isAppOf entryConst then return false
  let args := frame.getAppArgs
  if args.isEmpty then return false
  let a := stripLets args.back!
  let b := stripLets body
  if a == b then return true
  withTransparency .reducible (isDefEq a b)

private partial def bodiesOf (topBinders : FVarIdSet) (returned entryCursor : Expr)
    (remCursor? : Option Expr) (frameOk allowPrefixAppend : Bool) (fuel : Nat) (body : Expr) :
    MetaM (Array (Name × String × String × Json)) := do
  if fuel == 0 then return #[]
  let body := body.consumeMData.headBeta
  if let .letE _ _ value body _ := body then
    return ← bodiesOf topBinders returned entryCursor remCursor? frameOk allowPrefixAppend (fuel - 1) (body.instantiate1 value)
  let head := body.getAppFn.constName?.getD .anonymous
  let args := body.getAppArgs
  if head.toString.startsWith twinPrefix then
    let env ← getEnv
    let canon := resolveAlias env 32 head
    let some info := env.find? canon
      | return #[(head, "direct", "restricted", Json.null)]
    let paramCount ← forallTelescope info.type fun xs _ => pure xs.size
    if args.size != paramCount then
      return #[(head, "direct", "restricted", Json.null)]
    let (shape, splitInfo) ← classifySplit topBinders args returned entryCursor remCursor? frameOk allowPrefixAppend
    return #[(head, "direct", shape, splitInfo)]
  if head == `Leap.Host.Occurrence.Body.mutual && args.size == 7 then
    let members ← indexedMembers args[4]! args[5]!
    let idx := stripLets args[5]!
    let mutArgs := if idx.isFVar then #[idx, args[6]!] else #[args[6]!]
    let shape :=
      if ← isUnrestrictedArgs topBinders mutArgs returned entryCursor remCursor? frameOk allowPrefixAppend then
        "unrestricted"
      else
        "restricted"
    return members.map (·, "indexed", shape, Json.null)
  if head == `Leap.Host.Occurrence.MBody.ofBody then
    return ← bodiesOf topBinders returned entryCursor remCursor? frameOk allowPrefixAppend (fuel - 1) body.appArg!
  if head == `Leap.Host.Occurrence.Body.bind || head == `Leap.Host.Occurrence.MBody.bind then
    return #[]
  if let some next ← unfoldDefinition? body then
    return ← bodiesOf topBinders returned entryCursor remCursor? frameOk allowPrefixAppend (fuel - 1) next
  return #[]

private partial def returningBody (topBinders : FVarIdSet) (returnedArg : Expr) (fuel : Nat) (run : Expr) :
    MetaM (Array (Name × String × String × Json)) := do
  if fuel == 0 then return #[]
  let run := run.consumeMData.headBeta
  if let .letE _ _ value body _ := run then
    return ← returningBody topBinders returnedArg (fuel - 1) (body.instantiate1 value)
  let head := run.getAppFn.constName?.getD .anonymous
  let args := run.getAppArgs
  if head == `Leap.Host.Occurrence.Body.eval && args.size == 5 then
    let body := args[2]!
    let frame := args[3]!
    let entryCursor := args[4]!
    let frameOk ← isEntryFrame `Leap.Host.Occurrence.Body.entry body frame
    let r := stripLets returnedArg
    let (retExpr, remCursor?) :=
      if r.isAppOfArity ``Prod.mk 4 then (r.getArg! 2, some (r.getArg! 3))
      else (r, none)
    return ← bodiesOf topBinders retExpr entryCursor remCursor? frameOk true 16 body
  if head == `Leap.Host.PureRun.bodyAt && args.size == 3 then
    let body := args[1]!
    let entryCursor := args[2]!
    return ← bodiesOf topBinders returnedArg entryCursor none true false 16 body
  if head == `Leap.Host.Occurrence.MBody.evalWith && args.size == 9 then
    let body := args[6]!
    let frame := args[7]!
    let entryCursor := args[8]!
    let frameOk ← isEntryFrame `Leap.Host.Occurrence.MBody.entry body frame
    let r := stripLets returnedArg
    let (retExpr, remCursor?) :=
      if r.isAppOfArity ``Prod.mk 4 then (r.getArg! 2, some (r.getArg! 3))
      else (r, none)
    return ← bodiesOf topBinders retExpr entryCursor remCursor? frameOk false 16 body
  if head == `Aeneas.Std.bind || head == `Leap.Host.bindCore then return #[]
  if let some next ← unfoldDefinition? run then
    return ← returningBody topBinders returnedArg (fuel - 1) next
  return #[]

private partial def fromPremise (topBinders : FVarIdSet) (fuel : Nat) (premise : Expr) :
    MetaM (Array (Name × String × String × Json)) := do
  if fuel == 0 then return #[]
  let premise := premise.consumeMData.headBeta
  if let .letE _ _ value body _ := premise then
    return ← fromPremise topBinders (fuel - 1) (body.instantiate1 value)
  if let some (_, lhs, rhs) := premise.eq? then
    if rhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody topBinders rhs.appArg! 16 lhs
    if lhs.isAppOf `Aeneas.Std.Result.ok then
      return ← returningBody topBinders lhs.appArg! 16 rhs
    return #[]
  if premise.isAppOfArity ``And 2 then
    return (← fromPremise topBinders (fuel - 1) (premise.getArg! 0)) ++
      (← fromPremise topBinders (fuel - 1) (premise.getArg! 1))
  if let some unfolded ← unfoldDefinition? premise then
    -- A named run wrapper can reduce to an equality. Do not mine invariant
    -- predicates for nested runs by unfolding their conjunctions.
    unless unfolded.isAppOf ``And do return ← fromPremise topBinders (fuel - 1) unfolded
  return #[]

private def indexedMembersCallback (family index : Expr) : MetaM (Array (Name × String)) := do
  let some declName := family.constName? | return #[(.anonymous, "indexed-unresolved")]
  unless declName.toString.startsWith twinPrefix && declName.getString! == "members" do
    return #[(declName, "indexed-unresolved")]
  let some value := ((← getEnv).find? declName).bind ConstantInfo.value?
    | return #[(declName, "indexed-unresolved")]
  let members := familyMembers value
  if members.isEmpty then return #[(declName, "indexed-unresolved")]
  let value ← whnf (mkProj ``Fin 0 index)
  if let some i ← getNatValue? value then
    if let some member := members[i]? then
      return #[(member, "indexed-callback")]
    return #[(declName, "indexed-unresolved")]
  if index.isFVar then
    return members.map (·, "indexed-callback")
  return #[(declName, "indexed-unresolved")]

private def isRunHead (n : Name) : Bool :=
  n == `Leap.Host.Occurrence.Body.eval ||
  n == `Leap.Host.PureRun.bodyAt ||
  n == `Leap.Host.Occurrence.MBody.evalWith

private def mentionsRunHead (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .const n _ => isRunHead n
    | _ => false).isSome

private partial def bodiesOfCallback (fuel : Nat) (body : Expr) : MetaM (Array (Name × String)) := do
  let body := body.consumeMData.headBeta
  if let .letE _ _ value body _ := body then
    return ← bodiesOfCallback fuel (body.instantiate1 value)
  let head := body.getAppFn.constName?.getD .anonymous
  let args := body.getAppArgs
  if head.toString.startsWith twinPrefix then return #[(head, "callback")]
  if head == `Leap.Host.Occurrence.Body.mutual && args.size == 7 then
    return ← indexedMembersCallback args[4]! args[5]!
  if head == `Leap.Host.Occurrence.MBody.ofBody then
    return ← bodiesOfCallback fuel body.appArg!
  if head == `Leap.Host.Occurrence.Body.bind || head == `Leap.Host.Occurrence.MBody.bind then
    return #[(head, "callback-unresolved")]
  if let some next ← unfoldDefinition? body then
    if fuel == 0 then return #[(head, "callback-unresolved")]
    return ← bodiesOfCallback (fuel - 1) next
  return #[(.anonymous, "callback-unresolved")]

private partial def returningBodyCallback (fuel : Nat) (run : Expr) : MetaM (Array (Name × String)) := do
  let run := run.consumeMData.headBeta
  if let .letE _ _ value body _ := run then
    return ← returningBodyCallback fuel (body.instantiate1 value)
  let head := run.getAppFn.constName?.getD .anonymous
  let args := run.getAppArgs
  let bodyPosition :=
    if head == `Leap.Host.Occurrence.Body.eval then some 2
    else if head == `Leap.Host.PureRun.bodyAt then some 1
    else if head == `Leap.Host.Occurrence.MBody.evalWith then some 6
    else none
  if let some position := bodyPosition then
    let some body := args[position]? | return #[(head, "callback-unresolved")]
    let found ← bodiesOfCallback 16 body
    if found.isEmpty then return #[(.anonymous, "callback-unresolved")]
    return found
  if head == `Aeneas.Std.bind || head == `Leap.Host.bindCore then return #[]
  if let some next ← unfoldDefinition? run then
    if fuel == 0 then return #[(head, "callback-unresolved")]
    return ← returningBodyCallback (fuel - 1) next
  return #[]

private partial def scanRunsInCallback (fuel : Nat) (expr : Expr) : MetaM (Array (Name × String)) := do
  let expr := expr.consumeMData.headBeta
  if let .letE _ _ value body _ := expr then
    return ← scanRunsInCallback fuel (body.instantiate1 value)
  if expr.isForall then
    return ← forallTelescope expr fun args body => do
      let mut out := #[]
      for arg in args do
        out := out ++ (← scanRunsInCallback fuel (← inferType arg))
      return out ++ (← scanRunsInCallback fuel body)
  if expr.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope (expr.getArg! 1) fun xs body => do
      let mut out := #[]
      for x in xs do
        out := out ++ (← scanRunsInCallback fuel (← inferType x))
      return out ++ (← scanRunsInCallback fuel body)
  if expr.isAppOfArity ``And 2 || expr.isAppOfArity ``Or 2 || expr.isAppOfArity ``Iff 2 then
    return (← scanRunsInCallback fuel (expr.getArg! 0)) ++
      (← scanRunsInCallback fuel (expr.getArg! 1))
  if expr.isAppOfArity ``Not 1 then
    return ← scanRunsInCallback fuel (expr.getArg! 0)
  if let some (_, lhs, rhs) := expr.eq? then
    return (← returningBodyCallback 16 lhs) ++ (← returningBodyCallback 16 rhs)
  if let some unfolded ← unfoldDefinition? expr then
    let unfolded := unfolded.consumeMData.headBeta
    if unfolded.eq?.isSome || unfolded.isLet then
      if fuel == 0 then return #[(expr.getAppFn.constName?.getD .anonymous, "callback-unresolved")]
      return ← scanRunsInCallback (fuel - 1) unfolded
  return #[]

private partial def callbacksFromPremise (declName : Name) (unfoldFuel : Nat) (inStruct : Bool)
    (premise : Expr) : MetaM (Array (Name × String)) := do
  let premise := premise.consumeMData.headBeta
  if let .letE _ _ value body _ := premise then
    return ← callbacksFromPremise declName unfoldFuel inStruct (body.instantiate1 value)
  if premise.isForall then
    let found ← scanRunsInCallback 12 premise
    if found.isEmpty && mentionsRunHead premise then
      return #[(.anonymous, "callback-unresolved")]
    return found
  if premise.isAppOfArity ``Not 1 then
    let inner := premise.getArg! 0
    let found ← scanRunsInCallback 12 inner
    if found.isEmpty && mentionsRunHead inner then
      return #[(.anonymous, "callback-unresolved")]
    return found
  if premise.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope (premise.getArg! 1) fun xs body => do
      let mut out := #[]
      for x in xs do
        out := out ++ (← callbacksFromPremise declName unfoldFuel inStruct (← inferType x))
      return out ++ (← callbacksFromPremise declName unfoldFuel inStruct body)
  if premise.isAppOfArity ``And 2 || premise.isAppOfArity ``Or 2 || premise.isAppOfArity ``Iff 2 then
    return (← callbacksFromPremise declName unfoldFuel inStruct (premise.getArg! 0)) ++
      (← callbacksFromPremise declName unfoldFuel inStruct (premise.getArg! 1))
  let fn := premise.getAppFn
  if !inStruct && (← isProp premise) then
    if let some fnName := fn.constName? then
      let env ← getEnv
      if isStructure env fnName && fnName != ``And && fnName != ``Exists && fnName != ``Prod &&
          fnName != ``Or && fnName != ``Iff && fnName != ``Eq then
        let ctor := getStructureCtor env fnName
        let args := premise.getAppArgs
        if ctor.numParams ≤ args.size then
          let ctorHead := mkAppN (mkConst ctor.name fn.constLevels!) (args.extract 0 ctor.numParams)
          let ctorType ← inferType ctorHead
          return ← forallTelescope ctorType fun fields _ => do
            let mut out := #[]
            for field in fields do
              out := out ++ (← callbacksFromPremise declName unfoldFuel true (← inferType field))
            return out
  if let some unfolded ← withTransparency .all (unfoldDefinition? premise) then
    if unfoldFuel > 0 then
      if unfolded.isForall || unfolded.isAppOf ``And || unfolded.isAppOf ``Or ||
          unfolded.isAppOf ``Iff || unfolded.isAppOf ``Not || unfolded.isAppOf ``Exists ||
          unfolded.isLet then
        return ← callbacksFromPremise declName (unfoldFuel - 1) inStruct unfolded
      else if !inStruct then
        return ← callbacksFromPremise declName (unfoldFuel - 1) inStruct unfolded
    else if mentionsRunHead unfolded then
      logInfo m!"FUEL_EXHAUSTED\t{declName}\tpremise\t{fn.constName?.getD .anonymous}"
  return #[]

private partial def callbacksFromConclusion (declName : Name) (unfoldFuel : Nat) (inStruct : Bool)
    (expr : Expr) : MetaM (Array (Name × String)) := do
  let expr := expr.consumeMData.headBeta
  if let .letE _ _ value body _ := expr then
    return ← callbacksFromConclusion declName unfoldFuel inStruct (body.instantiate1 value)
  if expr.isForall then
    return ← forallTelescope expr fun binders body => do
      let mut out := #[]
      for binder in binders do
        out := out ++ (← callbacksFromPremise declName 2 false (← inferType binder))
      return out ++ (← callbacksFromConclusion declName unfoldFuel inStruct body)
  if expr.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope (expr.getArg! 1) fun xs body => do
      let mut out := #[]
      for x in xs do
        let dom ← inferType x
        if (← isProp dom) then
          out := out ++ (← callbacksFromConclusion declName unfoldFuel inStruct dom)
      return out ++ (← callbacksFromConclusion declName unfoldFuel inStruct body)
  if expr.isAppOfArity ``And 2 || expr.isAppOfArity ``Or 2 then
    return (← callbacksFromConclusion declName unfoldFuel inStruct (expr.getArg! 0)) ++
      (← callbacksFromConclusion declName unfoldFuel inStruct (expr.getArg! 1))
  if expr.isAppOfArity ``Iff 2 then
    let a := expr.getArg! 0
    let b := expr.getArg! 1
    return (← callbacksFromPremise declName 2 false a) ++
      (← callbacksFromPremise declName 2 false b) ++
      (← callbacksFromConclusion declName unfoldFuel inStruct a) ++
      (← callbacksFromConclusion declName unfoldFuel inStruct b)
  if expr.isAppOfArity ``Not 1 then
    return ← callbacksFromPremise declName 2 false (expr.getArg! 0)
  if expr.eq?.isSome then
    return #[]
  let fn := expr.getAppFn
  if !inStruct && (← isProp expr) then
    if let some fnName := fn.constName? then
      let env ← getEnv
      if isStructure env fnName && fnName != ``And && fnName != ``Exists && fnName != ``Prod &&
          fnName != ``Or && fnName != ``Iff && fnName != ``Eq then
        let ctor := getStructureCtor env fnName
        let args := expr.getAppArgs
        if ctor.numParams ≤ args.size then
          let ctorHead := mkAppN (mkConst ctor.name fn.constLevels!) (args.extract 0 ctor.numParams)
          let ctorType ← inferType ctorHead
          return ← forallTelescope ctorType fun fields _ => do
            let mut out := #[]
            for field in fields do
              let fty ← inferType field
              if (← isProp fty) then
                out := out ++ (← callbacksFromConclusion declName unfoldFuel true fty)
            return out
  if let some unfolded ← withTransparency .all (unfoldDefinition? expr) then
    if unfoldFuel > 0 then
      if unfolded.isForall || unfolded.isAppOf ``And || unfolded.isAppOf ``Or ||
          unfolded.isAppOf ``Iff || unfolded.isAppOf ``Not || unfolded.isAppOf ``Exists ||
          unfolded.isLet then
        return ← callbacksFromConclusion declName (unfoldFuel - 1) inStruct unfolded
      else if !inStruct && (← isProp unfolded) then
        return ← callbacksFromConclusion declName (unfoldFuel - 1) inStruct unfolded
    else if mentionsRunHead unfolded then
      logInfo m!"FUEL_EXHAUSTED\t{declName}\tconclusion\t{fn.constName?.getD .anonymous}"
  return #[]

private def emitDeclaration (env : Environment) (declName : Name) : MetaM Unit := do
  let some info := env.find? declName
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "missing", .arr #[], .arr #[], .arr #[]]).compress}"
      return
  let .thmInfo thm := info
    | logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str "not-theorem", .arr #[], .arr #[], .arr #[]]).compress}"
      return
  let axioms ← collectAxioms declName
  let (runs, callbacks) ← forallTelescope thm.type fun premises conclusion => do
    let topBinders : FVarIdSet := premises.foldl (fun s e => s.insert e.fvarId!) {}
    let runs ← premises.mapM fun premise => do fromPremise topBinders 12 (← inferType premise)
    let cbPrem ← premises.mapM fun premise => do callbacksFromPremise declName 2 false (← inferType premise)
    let cbConcl ← callbacksFromConclusion declName 2 false conclusion
    return (runs.flatten, cbPrem.flatten ++ cbConcl)
  let runs := runs.map fun (body, mode, shape, splitInfo) =>
    Json.arr #[.str body.toString, .str mode, .str shape, splitInfo]
  let callbacks := callbacks.map fun (body, mode) => Json.arr #[.str body.toString, .str mode]
  let status := if axioms.contains `sorryAx then "open" else "checked"
  logInfo m!"CONTRACT\t{(Json.arr #[.str declName.toString, .str status, toJson (axioms.map Name.toString), .arr runs, .arr callbacks]).compress}"

end RunContracts

run_cmd do
  let some path ← IO.getEnv "LEAP_RUN_CONTRACT_DECLARATIONS"
    | throwError "The mapping tool supplies the reviewed declaration names"
  let names := (← IO.FS.readFile path).splitOn "\n"
  let env ← getEnv
  Elab.Command.liftTermElabM do
    for declName in names do
      unless declName.isEmpty do RunContracts.emitDeclaration env declName.toName
