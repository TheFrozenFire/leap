module

public meta import Lean

/-!
# Symbols no generated core may name

`refuse_in_cores [s₁, …] with [r₁, …]` checks every constant the current module declares, of any kind, and the extra
roots `rⱼ`: no constant in their transitive closure is one of the `sᵢ`. The closure follows, from each constant, the
constants named anywhere in its type; in the value of a definition or opaque constant; an inductive type's
constructors and mutual block; a constructor's type; a recursor's block and the right-hand sides of its rules; and
the structure of every primitive projection. Nothing is erased: types, proofs inside values, and arguments are all
followed. Only the value of a theorem is not, which no value depends on.

A generated core is therefore a definition that does not mention the source it implements: its body is an unindexed
`Body α`, and its link to the source is a theorem in a module of its own. `gen-host-graph.py` emits the command, with
its `REFUSED` set, at the end of every core module it generates.

Every refused symbol is an axiom, an opaque constant, or a definition sealed by `aeneas/seal-stand-ins.py`: its value
is projection 0 of an opaque constant applied to its own binders. The kernel cannot unfold any of them, so a core
cannot type against a source occurrence of one without a read. The opaque constant and the `source` definition of a
sealed symbol are refused with it.
-/

public meta section

open Lean Elab Command Meta

namespace Leap.Host.Refused

/-- The constants an expression names, with the structure of every primitive projection. -/
def exprConsts (e : Expr) : MetaM NameSet := do
  let found ← IO.mkRef ({} : NameSet)
  forEachExpr e fun sub => match sub with
    | .const n _ => found.modify (·.insert n)
    | .proj s _ _ => found.modify (·.insert s)
    | _ => pure ()
  found.get

/-- The constants one declaration leads to. -/
def edges (info : ConstantInfo) : MetaM NameSet := do
  let mut out ← exprConsts info.type
  match info with
  | .defnInfo d => out := out.append (← exprConsts d.value)
  | .opaqueInfo o => out := out.append (← exprConsts o.value)
  | .inductInfo i => out := (i.ctors ++ i.all).foldl (·.insert ·) out
  | .ctorInfo c => out := out.insert c.induct
  | .recInfo r =>
    out := r.all.foldl (·.insert ·) out
    for rule in r.rules do out := out.append (← exprConsts rule.rhs)
  | _ => pure ()
  return out

/-- The path from `root` to the first refused constant its closure reaches. Constants whose closure is known to reach
no refused symbol are not followed again, and a closure that reaches none joins them. -/
def reachesRefused (refused : NameSet) (safe : IO.Ref NameSet) (root : Name) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut head := 0
  let known ← safe.get
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    if refused.contains n then
      let mut path := [n]
      let mut cur := n
      while cur != root do
        cur := parent.getD cur root
        path := cur :: path
      return some path
    if known.contains n then continue
    let some info := env.find? n | continue
    for m in ← edges info do
      unless seen.contains m do
        seen := seen.insert m
        parent := parent.insert m n
        queue := queue.push m
  safe.modify fun s => seen.foldl (·.insert ·) s
  return none

/-- The opaque constant a sealed definition projects: its value is, under its binders `xs`, projection 0 of `c xs`
(as `Subtype.val` or as a primitive projection), with `c` an opaque constant or axiom. -/
def sealedBy (env : Environment) (d : DefinitionVal) : Option Name := do
  let mut body := d.value
  let mut n := 0
  while body.isLambda do
    body := body.bindingBody!
    n := n + 1
  let sealed ← match body with
    | .proj ``Subtype 0 x => some x
    | e => if e.isAppOfArity ``Subtype.val 3 then some e.appArg! else none
  let .const c us := sealed.getAppFn | none
  guard (us == d.levelParams.map Level.param)
  guard (sealed.getAppArgs == (List.range n).reverse.toArray.map Expr.bvar)
  -- An importing module sees an opaque constant of the module system as an axiom: either is irreducible.
  match env.find? c with
  | some (.opaqueInfo _) | some (.axiomInfo _) => return c
  | _ => none

/-- A refused symbol is an axiom, an opaque constant or a sealed definition, whose opaque constant and `source`
definition are refused with it. Any other definition is an error: the kernel could unfold it. -/
def refusedClosure (env : Environment) (names : Array Name) : Except MessageData NameSet := do
  let mut refused : NameSet := {}
  for x in names do
    refused := refused.insert x
    match env.find? x with
    | some (.axiomInfo _) | some (.opaqueInfo _) => pure ()
    | some (.defnInfo d) =>
      let some c := sealedBy env d | throw m!"the refused {x} is a definition the kernel can unfold"
      refused := refused.insert c
      if env.contains (x ++ `source) then refused := refused.insert (x ++ `source)
    | _ => throw m!"the refused {x} is neither an axiom, an opaque constant nor a sealed definition"
  return refused

/-- Fail on the first root whose closure reaches a refused symbol. -/
def checkRoots (names : Array Name) (roots : Array Name) : CommandElabM Unit := do
  let refused ← match refusedClosure (← getEnv) names with
    | .ok r => pure r
    | .error e => throwError e
  let safe ← IO.mkRef ({} : NameSet)
  for n in roots do
    if let some path ← liftTermElabM (reachesRefused refused safe n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  logInfo m!"{roots.size} constants reach no refused symbol"

/-- Fail on the first constant of this module, or listed extra root, whose closure reaches a refused symbol. -/
elab "refuse_in_cores " "[" names:ident,* "]" " with " "[" extra:ident,* "]" : command => do
  let listed ← names.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let mut roots : Array Name := #[]
  for (n, _) in (← getEnv).constants.map₂ do
    roots := roots.push n
  for id in extra.getElems do
    roots := roots.push (← liftCoreM (realizeGlobalConstNoOverload id))
  checkRoots listed roots

/-- The argument of the full application `e` at the binder named `n` of its head constant. -/
def argNamed (e : Expr) (n : Name) : MetaM Expr := do
  let c := e.getAppFn.constName!
  -- The binders as written in the constant's type: no reduction, so the walk stays linear in the term.
  let rec binders : Expr → Array Name → Array Name
    | .forallE x _ b _, acc => binders b (acc.push x)
    | _, acc => acc
  let names := binders (← getConstInfo c).type #[]
  unless e.getAppNumArgs == names.size do throwError "{c} is not fully applied in {e}"
  let some i := names.findIdx? (· == n) | throwError "{c} has no binder {n}"
  return e.getAppArgs[i]!

/-- Whether `c` is declared by a module under `pfx`. -/
def declaredUnder (pfx c : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? c | return false
  return pfx.isPrefixOf env.allImportedModuleNames[idx.toNat]!

/-- `e` with the auxiliary proofs that elaborating `owner` abstracted (`owner._proof_n`) unfolded at its head. -/
partial def unfoldAuxProofs (owner : Name) (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  let .const c us := e.getAppFn | return e
  unless owner.isPrefixOf c && c.isInternal do return e
  -- The module's own view: a public theorem's exported view is an axiom.
  let .thmInfo info ← withoutExporting (getConstInfo c) | throwError "the auxiliary proof {c} is no theorem"
  unfoldAuxProofs owner ((info.value.instantiateLevelParams info.levelParams us).beta e.getAppArgs)

/-- Every arm equation of `arms` (each `ArmEquation.mk` in its value) implements its source either by a derived core
with its recovery, from the gated core modules and the walked recovery modules, or by lifting a source term whose
closure reaches no refused symbol. The arm equations name their sources by design, so the module-wide gate does not
apply to them. -/
elab "refuse_in_arms " "[" names:ident,* "]" " at " arms:ident : command => do
  let listed ← names.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let refused ← match refusedClosure (← getEnv) listed with
    | .ok r => pure r
    | .error e => throwError e
  let armsName ← liftCoreM (realizeGlobalConstNoOverload arms)
  let some value := (← getConstInfo armsName).value? | throwError "{armsName} has no value"
  let safe ← IO.mkRef ({} : NameSet)
  let count ← liftTermElabM do
    let found ← IO.mkRef (#[] : Array Expr)
    let arity := (← getConstInfo `Leap.EndStatement.ArmEquation.mk).type.getForallBinderNames.length
    -- Each full application; its spine's partial applications are visited too.
    forEachExpr value fun e => do
      if e.isAppOfArity `Leap.EndStatement.ArmEquation.mk arity then found.modify (·.push e)
    let found ← found.get
    if found.isEmpty then throwError "{armsName} has no arm equation"
    -- Every arm is an `ArmEquation.mk` the walk reads: no other constant of the value builds an arm equation.
    let rec conclusion : Expr → Expr
      | .forallE _ _ b _ => conclusion b
      | e => e
    for c in (← exprConsts value) do
      if c != `Leap.EndStatement.ArmEquation.mk &&
          (conclusion (← getConstInfo c).type).isConstOf `Leap.EndStatement.ArmEquation then
        throwError "{c} builds an arm equation of {armsName} that is no ArmEquation.mk"
    for arm in found do
      let body := (← argNamed arm `body).headBeta
      if body.isAppOf `Leap.Host.Implementation.lift then
        for c in (← exprConsts (← argNamed body `f)) do
          if let some path ← reachesRefused refused safe c then
            throwError "a lifted arm reaches the refused symbol {path.getLast!}: {path}"
      else if body.isAppOf `Leap.Host.Occurrence.BodyImplementation.implementation then
        let impl := (← argNamed body `b).headBeta
        unless impl.isAppOf `Leap.Host.Occurrence.BodyImplementation.mk do throwError "an arm body that is no core: {impl}"
        let some core := (← argNamed impl `body).getAppFn.constName? | throwError "an arm body that is no core: {impl}"
        let some recovery := (← unfoldAuxProofs armsName (← argNamed impl `recovers)).getAppFn.constName?
          | throwError "an arm body without a recovery: {impl}"
        unless ← declaredUnder `LeapRefinement.Host.Generated.Bodies core do
          throwError "the arm core {core} is not declared by a gated core module"
        for c in (← exprConsts (mkAppN (mkConst `Unit) (← argNamed impl `body).getAppArgs)) do
          if let some path ← reachesRefused refused safe c then
            throwError "an argument of the arm core {core} reaches the refused symbol {path.getLast!}: {path}"
        unless recovery == core ++ `recovers && (← declaredUnder `LeapRefinement.Host.Generated.Recovers recovery) do
          throwError "the arm recovery {recovery} is not {core}'s from a walked recovery module"
      else throwError "an arm body that is neither a lifted source nor a derived core: {body}"
    return found.size
  logInfo m!"{count} arm equations lift only device-free sources or use derived cores"

end Leap.Host.Refused
