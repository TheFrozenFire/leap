module

public import LeapRefinement.Host.BodyComposition
public meta import Lean

/-!
# Deriving the body of every site-reaching function instance

`derive_host_bodies f₁ … fₙ` declares `Leap.Host.Generated.Body.fᵢ : ∀ args, BodyImplementation (fᵢ args)` for each
monomorphic source function `fᵢ`, and a body for every instance it reaches: a generic function applied to its type
and dictionary arguments (the binders that are types, or whose names end in `Inst`) gets one body per instance,
`Body.g.i<hash>.<module>`, which later commands reuse.

A body follows the unfolded source: binds, tuple continuations, `let`s, matches and conditionals keep their shape,
and a subterm that reaches no host site is lifted. A call is implemented by, in order:
* a rule, a definition in `Leap.Host.Generated.Rule` whose type is `∀ args, BodyImplementation (callee args)`. Its
  leading binders of finite enumeration types (the site kinds) range over every value. Exactly one instantiation must
  apply;
* the projection of a concrete dictionary, reduced to the method it names;
* the body of the callee's instance. A single `partial_fixpoint` callee is compiled by `BodyImplementation.fix`:
  its local member unfolds the callee's equation, and its recursive calls are `MBodyImpl.call`.

A site-reaching subterm in an argument, a match discriminant or a condition, a rule with no or more than one
applying instantiation, and a mutually recursive callee are errors.
-/

public meta section

open Lean Meta Elab Tactic Command

namespace Leap.Host.DeriveBodies

def bodyNs : Name := `Leap.Host.Generated.Body
def ruleNs : Name := `Leap.Host.Generated.Rule

structure Context where
  /-- Rule constants by the source function they implement. -/
  rules : NameMap (Array Name)
  /-- Constants whose value reaches a rule's source function. -/
  reaching : NameSet
  /-- Instance bodies by instance. -/
  bodies : IO.Ref (Std.HashMap Expr Name)
  /-- The instances whose bodies are being derived. -/
  pending : IO.Ref (Std.HashSet Expr)
  /-- The source function whose body is being derived: a site rule named for it wins over the others. -/
  owner : IO.Ref Name

/-- The source function a `∀ args, BodyImplementation (f …)` or `MBodyImpl` type implements. -/
def implementedHead (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun _ ty => do
    let ty ← whnfR ty
    unless ty.isAppOf ``Leap.Host.Occurrence.BodyImplementation do return none
    return ty.appArg!.getAppFn.constName?

def kernelName (n : Name) : Bool := n.getRoot == `Kernel

/-- The rules, every constant's reach, and the instance bodies imported or declared so far. -/
def context : MetaM Context := do
  let env ← getEnv
  let mut rules : NameMap (Array Name) := {}
  let mut bodies : Std.HashMap Expr Name := {}
  let mut uses : Std.HashMap Name (Array Name) := {}
  for (n, info) in env.constants.toList do
    if ruleNs.isPrefixOf n && !n.isInternal then
      if let some head ← implementedHead info.type then
        rules := rules.insert head ((rules.getD head #[]).push n)
    if bodyNs.isPrefixOf n && !(info matches .thmInfo _) then
      let key ← forallTelescopeReducing info.type fun xs ty => do
        let ty ← whnfR ty
        unless ty.isAppOf ``Leap.Host.Occurrence.BodyImplementation do return none
        let some n := ty.appArg!.getAppFn.constName? | return none
        let args := ty.appArg!.getAppArgs
        let static := args.extract 0 (args.size - xs.size)
        return some (mkAppN (.const n ty.appArg!.getAppFn.constLevels!) static)
      if let some key := key then bodies := bodies.insert key n
    if kernelName n then
      if let some value := info.value? (allowOpaque := true) then
        for c in value.getUsedConstants do
          uses := uses.insert c ((uses.getD c #[]).push n)
  let mut reaching : NameSet := {}
  let mut stack : Array Name := rules.toList.map (·.1) |>.toArray
  while h : stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if reaching.contains n then continue
    reaching := reaching.insert n
    stack := stack ++ uses.getD n #[]
  return { rules, reaching, bodies := ← IO.mkRef bodies, pending := ← IO.mkRef {}, owner := ← IO.mkRef .anonymous }

/-- `f` is a `partial_fixpoint`: its value, or the auxiliary definition it is packed into, is a `Lean.Order.fix`. -/
def isFixpoint (f : Name) : MetaM Bool := do
  let some value := (← getConstInfo f).value? | return false
  let fix (e : Expr) := (e.find? (·.isConstOf ``Lean.Order.fix)).isSome
  if fix value then return true
  for c in value.getUsedConstants do
    if f.isPrefixOf c && c != f then
      if let some v := (← getConstInfo c).value? then
        if fix v then return true
  return false

def marked (cx : Context) (e : Expr) : Bool :=
  (e.find? fun s => s.isConst && cx.reaching.contains s.constName!).isSome

/-- Every value of a finite enumeration type, built from constructors whose arguments are finite enumerations. -/
partial def enumerate (type : Expr) : MetaM (Option (Array Expr)) := do
  let type ← whnf type
  let some n := type.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  unless info.numParams == 0 && info.numIndices == 0 && !info.isRec do return none
  let mut out := #[]
  for ctor in info.ctors do
    let some values ← forallTelescope (← inferType (.const ctor [])) fun xs _ => do
        let mut products : Array (Array Expr) := #[#[]]
        for x in xs do
          let some vs ← enumerate (← inferType x) | return none
          products := products.flatMap fun p => vs.map p.push
        return some (products.map (mkAppN (.const ctor [])))
      | return none
    out := out ++ values
  return some out

/-- The rule's instantiations at every value of its leading kind binders. -/
partial def instantiate (e : Expr) : MetaM (Array Expr) := do
  match ← whnfR (← inferType e) with
  | .forallE _ d _ _ =>
    match ← enumerate d with
    | some vs => vs.flatMapM fun v => instantiate (mkApp e v)
    | none => return #[e]
  | _ => return #[e]

def instantiations (rule : Name) : MetaM (Array Expr) := do
  instantiate (← mkConstWithFreshMVarLevels rule)

def implementationName (type : Expr) : Option Name := do
  let head ← type.getAppFn.constName?
  if head == ``Leap.Host.Occurrence.BodyImplementation || head == ``Leap.Host.Occurrence.MBodyImpl then some head
  else none

/-- Close `goal` with `term : BodyImplementation original`, through `MBodyImpl.ofBody` in a local member. -/
def applyBody (goal : MVarId) (term : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let ty ← whnfR (← goal.getType)
    let goal ← if ty.isAppOf ``Leap.Host.Occurrence.MBodyImpl then do
        let [g] ← goal.apply (← mkConstWithFreshMVarLevels ``Leap.Host.Occurrence.MBodyImpl.ofBody)
          | throwError "ofBody"
        pure g
      else pure goal
    let [] ← goal.apply term | throwError "incomplete"
    return true
  catch _ =>
    s.restore
    return false

/-- The type and dictionary arguments that select a generic function's instance: a prefix of its binders. -/
def staticArity (f : Expr) : MetaM Nat := do
  forallTelescope (← inferType f) fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let isSort := (← whnf d.type).isSort
      let base := (nm.toList.reverse.dropWhile Char.isDigit).reverse.asString
      if !(isSort || base.endsWith "Inst") then break
      n := n + 1
    return n

/-- The recursive calls a local member resolves: the instances of its group, and how to build a call to one. -/
structure Local where
  keys : Array Expr
  call : Nat → Array Expr → MetaM Expr

/-- Tuple types, projections and tuples of a function's arguments, nested to the right; `Unit` for none. -/
def tupleType (tys : Array Expr) : MetaM Expr := do
  if tys.isEmpty then return mkConst ``Unit
  tys.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) tys.back!

def untuple (n : Nat) (p : Expr) : MetaM (Array Expr) := do
  if n == 0 then return #[]
  let mut out := #[]
  let mut cur := p
  for _ in [0:n - 1] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  return out.push cur

def tuple (vs : Array Expr) : MetaM Expr := do
  if vs.isEmpty then return mkConst ``Unit.unit
  vs.pop.foldrM (fun v acc => mkAppM ``Prod.mk #[v, acc]) vs.back!

/-- A function's tupled argument type `A`, its result type, and `F := fun p : A => f p.1 … pₙ`. -/
def tupled (key : Expr) : MetaM (Nat × Expr × Expr × Expr) := do
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    unless res.isApp do throwError "{key} does not return a Result"
    let out := res.appArg!
    let tys ← xs.mapM fun x => inferType x
    if tys.any (fun t => t.hasAnyFVar fun fv => xs.contains (.fvar fv)) || out.hasAnyFVar (fun fv => xs.contains (.fvar fv)) then
      throwError "dependent arguments of {key}"
    let A ← tupleType tys
    let F ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (mkAppN key (← untuple xs.size p))
    return (xs.size, A, out, F)

/-- `∀ i : Fin m, motive i` from one case per index, by nested `Fin.cases`. -/
partial def finFamily (m : Nat) (motive : Expr) (cases : Array Expr) : MetaM Expr := do
  if m == 0 then
    return ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 0)) fun i => do
      mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[(mkApp motive i).headBeta, i])
  let pred := mkApp (mkConst ``Fin) (mkNatLit (m - 1))
  let succMotive ← withLocalDeclD `i pred fun i => do
    mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i])).headBeta
  let rest ← finFamily (m - 1) succMotive (cases.extract 1 cases.size)
  mkAppOptM ``Fin.cases #[mkNatLit (m - 1), motive, cases[0]!, rest]

def finLit (n j : Nat) : MetaM Expr := do
  mkAppOptM ``Fin.mk #[mkNatLit n, mkNatLit j, ← mkDecideProof (← mkLt (mkNatLit j) (mkNatLit n))]

/-- Declare a noncomputable definition. -/
def declare (nm : Name) (type value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar then throwError "{nm} has metavariables"
  addDecl (.defnDecl (DefinitionVal.mk ⟨nm, [], type⟩ value .opaque .safe [nm]))
  modifyEnv (addNoncomputable · nm)

mutual

partial def derive (cx : Context) (loc : Option Local) (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let ty ← whnf (← instantiateMVars (← goal.getType))
    if ty.isForall then
      let (_, sub) ← goal.intro1P
      return ← derive cx loc sub
    let some impl := implementationName ty | throwError "expected a host implementation, got {ty}"
    let body := ty.appArg!.headBeta
    if body != ty.appArg! then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! body))
    let lift := do
      let [] ← goal.apply (← mkConstWithFreshMVarLevels (impl ++ `lift)) | throwError "failed to lift {body}"
    let isMarked := marked cx body ||
      (loc.any fun l => l.keys.any fun k => (body.find? (·.isConstOf k.getAppFn.constName!)).isSome)
    if !isMarked then return ← lift
    let head := body.getAppFn
    let args := body.getAppArgs
    if let .const c us := head then
      -- The local member's recursive call.
      if let some l := loc then
        if let some j := l.keys.findIdx? (·.getAppFn.constName! == c) then
          let key := l.keys[j]!
          let n := key.getAppNumArgs
          unless (← isDefEq (mkAppN head (args.extract 0 n)) key) do throwError "recursive call at another instance: {body}"
          let call ← l.call j (args.extract n args.size)
          unless (← isDefEq (← inferType call) ty) do throwError "recursive call type: {body}"
          goal.assign call
          return
      -- Rules.
      if let some rules := cx.rules.get? c then
        let mut applying := #[]
        for r in rules do
          for inst in ← instantiations r do
            let s ← saveState
            if (← applyBody goal inst) then applying := applying.push (r, inst)
            s.restore
        -- Sites of one source function at several callers carry the caller's name.
        if applying.size > 1 then
          let owner := (← cx.owner.get).replacePrefix `Kernel .anonymous |>.toString.replace "." "_"
          let named := applying.filter fun (r, _) => r.getString!.endsWith owner
          if named.size == 1 then applying := named
        match applying with
        | #[(_, inst)] => let _ ← applyBody goal inst; return
        | #[] => throwError "no rule for {c} applies to {body}"
        | _ => throwError "{applying.size} rules for {c} apply to {body}: {applying.map (·.1)}"
      -- A concrete dictionary's method.
      if let some info ← getProjectionFnInfo? c then
        if h : info.numParams < args.size then
          let s ← whnf args[info.numParams]
          if s.isAppOf info.ctorName then
            let field := s.getArg! ((← getConstInfoCtor info.ctorName).numParams + info.i)
            let next := (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta
            return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
      -- A library function (`core.mem.take` and the like) reaching a site through its arguments is unfolded in place.
      let structural := [``Bind.bind, ``Aeneas.Std.bind, ``Aeneas.Std.uncurry, ``ite, ``dite]
      if !kernelName c && !structural.contains c && (← getConstInfo c).isDefinition && !(← isMatcher c) &&
          !(← isFixpoint c) then
        if let some next ← unfoldDefinition? body then
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
      -- The callee instance's body; a callee whose dictionary names this group's members is unfolded in place.
      if kernelName c && (← getConstInfo c).isDefinition && !(← isMatcher c) then
        let n ← staticArity head
        if args.size < n then throwError "partial application {body}"
        let static := args.extract 0 n
        let dynamic := args.extract n args.size
        if dynamic.any (marked cx) then throwError "nested host instruction at {body}"
        let ofGroup := loc.any fun l => static.any fun a => l.keys.any fun k =>
          (a.find? (·.isConstOf k.getAppFn.constName!)).isSome
        if ofGroup then
          if ← isFixpoint c then throwError "recursive {c} at a dictionary of its caller's group: {body}"
          let some next ← unfoldDefinition? body | throwError "cannot unfold {c}"
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
        let nm ← ensureBody cx c us static
        unless (← applyBody goal (← mkConstWithFreshMVarLevels nm)) do
          throwError "the body {nm} does not implement {body}"
        return
    if head.isConstOf ``Bind.bind || head.isConstOf ``Aeneas.Std.bind then
      let subs ← goal.apply (← mkConstWithFreshMVarLevels (impl ++ `bind))
      for sub in subs do derive cx loc sub
      return
    if head.isConstOf ``Aeneas.Std.uncurry then
      let some next ← unfoldDefinition? body | throwError "failed to open tuple continuation"
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    if body.isLet then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! (body.letBody!.instantiate1 body.letValue!)))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if m.discrs.any (marked cx) then throwError "host instruction in match discriminant: {body}"
      if m.discrs.size == 1 && m.alts.size == 1 then
        let d := m.discrs[0]!
        if (← inferType d).isAppOf ``Prod then
          let pair ← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.snd #[d]]
          let margs := args.set! (m.numParams + 1) pair
          if let some next ← reduceRecMatcher? (mkAppN head margs) then
            return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    if let some next ← reduceRecMatcher? body then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next))
    if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
      if let some d := m.discrs[0]? then
        let stx ← Term.exprToSyntax d
        setGoals [goal]
        evalTactic (← `(tactic| cases ($stx)))
        for sub in ← getGoals do derive cx loc sub
        return
    unless head.isConstOf ``ite || head.isConstOf ``dite do
      throwError "unsupported host call in {body}"
    if marked cx args[1]! then throwError "host instruction in branch condition: {body}"
    -- Each branch is the conditional's value under its hypothesis.
    let (α, c, inst, t, e) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
    let dep := head.isConstOf ``dite
    let mut subs := #[]
    let mut branches := #[]
    for (pos, hyp) in [(true, c), (false, mkNot c)] do
      let (branch, m) ← withLocalDeclD `h hyp fun h => do
        let value := if pos then (if dep then mkApp t h else t) else (if dep then mkApp e h else e)
        let eq ← mkAppOptM (if dep then (if pos then ``dif_pos else ``dif_neg) else (if pos then ``if_pos else ``if_neg))
          #[c, inst, h, α, t, e]
        let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! value.headBeta)
        return (← mkLambdaFVars #[h] (← mkAppM (impl ++ `of_eq) #[eq, m]), m.mvarId!)
      subs := subs.push m
      branches := branches.push branch
    goal.assign (← mkAppOptM ``dite #[ty, c, inst, branches[0]!, branches[1]!])
    for sub in subs do derive cx loc sub

/-- The body of `f` at its static arguments, declared on first use. -/
partial def ensureBody (cx : Context) (f : Name) (us : List Level) (static : Array Expr) : TacticM Name := do
  let key ← instantiateMVars (mkAppN (.const f us) static)
  if key.hasMVar || key.hasFVar || key.hasLevelParam then throwError "open instance {key}"
  if let some n := (← cx.bodies.get)[key]? then return n
  if (← cx.pending.get).contains key then throwError "{f} is mutually recursive with an instance in progress"
  cx.pending.modify (·.insert key)
  let module ← getMainModule
  let outer ← cx.owner.get
  cx.owner.set f
  let nm := if static.isEmpty then bodyNs ++ f
    else bodyNs ++ f ++ .mkSimple s!"i{hash key}" ++ module
  let info ← getConstInfo f
  if info.all.length > 1 then
    unless static.isEmpty do throwError "generic mutual block {info.all}"
    mutualBodies cx info.all.toArray
    let some n := (← cx.bodies.get)[key]? | throwError "mutual block {info.all} misses {f}"
    cx.owner.set outer
    return n
  let value ← withLCtx {} {} do
    let type ← forallTelescope (← inferType key) fun xs _ => do
      mkForallFVars xs (← mkAppM ``Leap.Host.Occurrence.BodyImplementation #[mkAppN key xs])
    let mvar ← mkFreshExprMVar type
    if info.value?.isSome then
      if ← isFixpoint f then
        fixBody cx f key mvar.mvarId!
      else
        let remaining ← Tactic.run mvar.mvarId! do
          let goal ← getMainGoal
          let (_, goal) ← goal.intros
          goal.withContext do
            let ty ← whnf (← goal.getType)
            let some next ← unfoldDefinition? ty.appArg! | throwError "cannot unfold {f}"
            derive cx none (← goal.change (mkApp ty.appFn! next))
        unless remaining.isEmpty do throwError "unsolved body goals for {f}"
    else throwError "{f} has no definition"
    let value ← instantiateMVars mvar
    if value.hasMVar then throwError "body of {key} has metavariables"
    pure (type, value)
  declare nm value.1 value.2
  cx.bodies.modify (·.insert key nm)
  cx.owner.set outer
  return nm

/-- A single `partial_fixpoint` instance, through `BodyImplementation.fix` over its tupled arguments. -/
partial def fixBody (cx : Context) (f : Name) (key : Expr) (goal : MVarId) : TacticM Unit := do
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    unless res.isApp do throwError "{f} does not return a Result"
    let out := res.appArg!
    let tys ← xs.mapM fun x => inferType x
    if tys.any (fun t => t.hasAnyFVar fun fv => xs.contains (.fvar fv)) then throwError "dependent arguments of {f}"
    let A ← tupleType tys
    let proj := untuple tys.size
    let F ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (mkAppN key (← proj p))
    let I := mkConst ``Unit
    let In := mkLambda `_ .default I A
    let Out := mkLambda `_ .default I out
    let target := mkLambda `_ .default I F
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[I, In, Out, target, out, mkApp F p |>.headBeta])
    let member ← mkFreshExprMVar memberType
    let loc : Local := { keys := #[key], call := fun _ vs => do
      mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.call #[I, In, Out, target, mkConst ``Unit.unit, ← tuple vs] }
    let remaining ← Tactic.run member.mvarId! do
      let (p, g) ← (← getMainGoal).intro1P
      g.withContext do
        let eq := mkAppN (← mkConstWithFreshMVarLevels eqn) (key.getAppArgs ++ (← proj (.fvar p)))
        let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
        let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl #[I, In, Out, target, out, rhs])
        g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq #[I, In, Out, target, out, lhs, rhs, eq, m])
        derive cx loc m.mvarId!
    unless remaining.isEmpty do throwError "unsolved member goals for {f}"
    let body ← mkAppOptM ``Leap.Host.Occurrence.BodyImplementation.fix
      #[A, out, F, ← instantiateMVars member, ← tuple xs]
    goal.assign (← mkLambdaFVars xs body)

/-- A mutual block of monomorphic `partial_fixpoint`s, through `BodyImplementation.mutual` indexed by `Fin n`. Each
member's local body, the block's argument, result and target families, and the members' family are definitions
`Body.f₀.{In, Out, target, members}` and `Body.fⱼ.member`; each member's body applies the block at its index. -/
partial def mutualBodies (cx : Context) (fs : Array Name) : TacticM Unit := do
  let keys := fs.map (Expr.const · [])
  for key in keys do cx.pending.modify (·.insert key)
  let shapes ← keys.mapM fun k => tupled k
  let n := fs.size
  let base := bodyNs ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let typeFamily ← mkArrow I (mkSort Level.one)
  let constMotive := mkLambda `_ .default I (mkSort Level.one)
  declare (base ++ `In) typeFamily (← finFamily n constMotive (shapes.map (·.2.1)))
  declare (base ++ `Out) typeFamily (← finFamily n constMotive (shapes.map (·.2.2.1)))
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let targetMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
  let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
  declare (base ++ `target) targetType (← finFamily n targetMotive (shapes.map (·.2.2.2)))
  let target := mkConst (base ++ `target)
  let loc : Local := { keys, call := fun j vs => do
    mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.call #[I, In, Out, target, ← finLit n j, ← tuple vs] }
  let mut members := #[]
  for j in [0:n] do
    let f := fs[j]!
    let (arity, A, out, F) := shapes[j]!
    let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl #[I, In, Out, target, out, (mkApp F p).headBeta])
    let outer ← cx.owner.get
    cx.owner.set f
    let member ← withLCtx {} {} do
      let member ← mkFreshExprMVar memberType
      let remaining ← Tactic.run member.mvarId! do
        let (p, g) ← (← getMainGoal).intro1P
        g.withContext do
          let eq := mkAppN (← mkConstWithFreshMVarLevels eqn) (← untuple arity (.fvar p))
          let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
          let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl #[I, In, Out, target, out, rhs])
          g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq #[I, In, Out, target, out, lhs, rhs, eq, m])
          derive cx loc m.mvarId!
      unless remaining.isEmpty do throwError "unsolved member goals for {f}"
      pure member
    cx.owner.set outer
    declare (bodyNs ++ f ++ `member) memberType member
    members := members.push (mkConst (bodyNs ++ f ++ `member))
  let membersMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
      mkForallFVars #[x] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[I, In, Out, target, mkApp Out i, mkApp (mkApp target i) x]))
  let membersType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp membersMotive i).headBeta
  declare (base ++ `members) membersType (← finFamily n membersMotive members)
  for j in [0:n] do
    let key := keys[j]!
    let type ← forallTelescope (← inferType key) fun xs _ => do
      mkForallFVars xs (← mkAppM ``Leap.Host.Occurrence.BodyImplementation #[mkAppN key xs])
    let value ← forallTelescope (← inferType key) fun xs _ => do
      mkLambdaFVars xs (← mkAppOptM ``Leap.Host.Occurrence.BodyImplementation.mutual
        #[I, In, Out, target, mkConst (base ++ `members), ← finLit n j, ← tuple xs])
    declare (bodyNs ++ fs[j]!) type value
    cx.bodies.modify (·.insert key (bodyNs ++ fs[j]!))

end

end Leap.Host.DeriveBodies

open Leap.Host.DeriveBodies in
/-- Declare the bodies of the named monomorphic source functions and of every instance they reach. -/
elab "derive_host_bodies" fs:(ppSpace ident)* : command => liftTermElabM do
  let cx ← context
  for f in fs do
    let nm ← realizeGlobalConstNoOverloadWithInfo f
    let info ← getConstInfo nm
    let mvar ← mkFreshExprMVar (mkConst ``Unit)
    let _ ← Tactic.run mvar.mvarId! do
      let _ ← ensureBody cx nm (info.levelParams.map fun _ => Level.zero) #[]
      (← getMainGoal).assign (mkConst ``Unit.unit)
