module

public meta import Lean

/-!
# Symbols no generated core may call

`refuse_in_cores [s₁, …] with [r₁, …]` checks every definition and opaque constant the current module declares, and the
extra roots `rⱼ`: no constant a value reaches, through the values of the definitions and opaque constants it names, is
one of the `sᵢ`. A body core that lifts a source function reaching a refused symbol therefore fails here: such a symbol
is reached only through a wired host site.

What is not followed, because it does not compute:
* proofs, and theorems (a `Factors` proof names the source function its core replaces);
* types other than propositions (a core's type indexes it by the source it implements, `Implementation call f`), and
  the parameter arguments of a constructor, projection or recursor application, which are those types' indices;
* the source of an `Equation` and the `original` of an `ArmEquation` where the record is built: those fields are the
  specification the core is proved against, not part of the core. Reading them back, by their projection or a
  primitive projection or an eliminator of the structure, is refused in every definition that is not a predicate: a
  specification predicate may name the source, a core may not touch it.
* an argument a definition's value does not use: one whose parameter occurs only in positions not followed. The
  `call` index of an `Implementation.read` and the `original` of a bind are such arguments. A parameter that is a
  proposition or returns one, and every parameter of a definition without a readable value, of generated kernel code
  or on a cycle, count as used. Arguments beyond a definition's leading lambdas, and every argument of a local or
  computed function, are read whole. The command logs every skipped argument as `definition#position`, and every
  cycle it meets.

An axiom's arguments are read whole, since `Classical.choice` turns its type argument into data: an argument that is a
type, or a family of types, is followed through its types and through the values of local `let`s it names. A value is
read as usual, because its own binder types are not observable. Constructor and projection parameters, specification
fields and proofs stay skipped: by proof irrelevance no value depends on a proof term. Within such a type, an argument
is skipped only if the definition's value, read whole, does not name its parameter. An argument a definition's value
reads whole, such as the type `Classical.ofNonempty` passes to `Classical.choice`, and every argument of a local or
computed function, is read whole at every call.

Propositions are followed: a `Decidable` instance of a proposition naming a refused symbol is data a core could branch
on. `gen-host-graph.py` emits the command, with its `REFUSED` set, at the end of every module it generates.
-/

public meta section

open Lean Elab Command Meta

namespace Leap.Host.Refused

/-- Constructor arguments that hold the specification a core is checked against. -/
def specificationFields : List (Name × Name) :=
  [(`Leap.Host.Equation, `source), (`Leap.EndStatement.ArmEquation, `original)]

/-- The argument positions of the specification fields, by constructor. -/
def specificationArgs (env : Environment) : Std.HashMap Name Nat := Id.run do
  let mut out := {}
  for (struct, field) in specificationFields do
    let some (.inductInfo info) := env.find? struct | continue
    let [ctor] := info.ctors | continue
    let some index := (getStructureFields env struct).idxOf? field | continue
    out := out.insert ctor (info.numParams + index)
  return out

/-- The projections that read a specification field back. -/
def specificationProjections : NameSet :=
  specificationFields.foldl (fun s (struct, field) => s.insert (struct ++ field)) {}

/-- How many leading arguments of an application of `n` are its inductive type's parameters. -/
def parameterArgs (env : Environment) (n : Name) : Nat :=
  match env.find? n with
  | some (.ctorInfo c) => c.numParams
  | some (.recInfo r) => r.numParams
  | _ => match env.getProjectionFnInfo? n with
    | some info => info.numParams
    | none => 0

/-- The value of a definition or opaque constant. -/
def computedValue? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- Generated kernel code and its models, whose values compute: every parameter counts as used. -/
def kernelModule (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => (env.allImportedModuleNames[i.toNat]!).getRoot ∈ [`Kernel, `KernelModel]

/-- How a definition's value uses a parameter: not at all, in a followed position, or read whole (passed to an axiom,
whose arguments are data however they are typed). -/
inductive Use where
  | unused | used | whole
  deriving BEq, Inhabited

/-- Which leading parameters of each definition its value uses, and the arguments skipped as unused. -/
structure Liveness where
  /-- `none` while the definition is being analysed: a cycle uses its arguments. -/
  cache : IO.Ref (Std.HashMap Name (Option (Array (Use × Bool))))
  skipped : IO.Ref (Std.HashSet (Name × Nat))
  /-- The definitions reached again while being analysed. -/
  cycles : IO.Ref NameSet

def Liveness.new : IO Liveness :=
  return { cache := ← IO.mkRef {}, skipped := ← IO.mkRef {}, cycles := ← IO.mkRef {} }

/-- How an argument past a constant's analysed parameters is used: a definition's (outside generated kernel code
and projections) may be a function it returns, so it is read whole; any other constant's is used. -/
def excessUse (env : Environment) (n : Name) : Use :=
  match env.find? n with
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    if kernelModule env n || env.isProjectionFn n then .used else .whole
  | _ => .used

/-- A type, or a function returning one. -/
def typeLike (e : Expr) : MetaM Bool := do
  if ← isType e then return true
  forallTelescopeReducing (← inferType e) fun _ b => pure b.isSort

mutual

/-- The constants and local variables a value names, outside proofs, non-propositional types, type parameters,
specification fields and the arguments a definition's value does not use; and the local variables read whole. An
argument read whole (an axiom's, or one a definition's value reads whole) that is a type or a family of types is
visited with its types and through the values of local `let`s, skipping only proofs (irrelevant to any value), type
parameters, specification fields and the arguments a definition's value does not name even so; a value is read as
usual. `whole` reads `e` so. -/
partial def collect (live : Liveness) (e : Expr) (whole : Bool := false) :
    MetaM (NameSet × FVarIdSet × FVarIdSet) := do
  let consts ← IO.mkRef ({} : NameSet)
  let fvars ← IO.mkRef ({} : FVarIdSet)
  let wholeFVars ← IO.mkRef ({} : FVarIdSet)
  let env ← getEnv
  let specification := specificationArgs env
  let rec visit (whole : Bool) (e : Expr) : MetaM Unit := do
    let skip ← try
        if ← isProof e then pure true
        else if whole then pure false
        else if ← isType e then pure !(← isProp e)
        else pure false
      catch _ => pure false
    if skip then return
    -- Only a type, or a family of types, is data when read whole: a value's own binder types are not observable.
    let whole ← if whole then (try typeLike e catch _ => pure true) else pure false
    match e with
    | .const n _ => consts.modify (·.insert n)
    | .fvar x =>
      if whole then
        unless (← wholeFVars.get).contains x do
          wholeFVars.modify (·.insert x)
          fvars.modify (·.insert x)
          if let some v ← x.getValue? then visit true v
      else fvars.modify (·.insert x)
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if let .const n _ := fn then
        if let some (.axiomInfo _) := env.find? n then
          consts.modify (·.insert n)
          for arg in args do visit true arg
          return
      visit whole fn
      -- The arguments of a local or computed function are read whole: it may pass them to an axiom.
      let (params, skipped, uses, excess) ← match fn with
        | .const n _ => do pure (parameterArgs env n, specification.get? n, ← usedParams live n, excessUse env n)
        | _ => pure (0, none, #[], Use.whole)
      for h : i in [params:args.size] do
        if skipped == some i then continue
        let (use, named) := uses[i]?.getD (excess, true)
        if whole then
          if named then visit true args[i]
          else if let .const n _ := fn then live.skipped.modify (·.insert (n, i))
        else match use with
          | .unused => if let .const n _ := fn then live.skipped.modify (·.insert (n, i))
          | .whole => visit true args[i]
          | .used => visit false args[i]
    | .lam n t b bi | .forallE n t b bi =>
      visit whole t
      withLocalDecl n bi t fun x => visit whole (b.instantiate1 x)
    | .letE n t v b _ =>
      visit whole t; visit whole v
      withLetDecl n t v fun x => visit whole (b.instantiate1 x)
    | .mdata _ b => visit whole b
    | .proj s i b =>
      for (struct, field) in specificationFields do
        if struct == s && (getStructureFields env s)[i]? == some field then
          consts.modify (·.insert (struct ++ field))
      visit whole b
    | _ => pure ()
  visit whole e
  return (← consts.get, ← fvars.get, ← wholeFVars.get)

/-- For each leading lambda of a definition's value, how the value uses it, and whether reading the value whole
names it. A parameter that is a proposition or returns one counts as used and named, as does every parameter of a
definition without a readable value, of generated kernel code, and of a definition being analysed (a cycle). -/
partial def usedParams (live : Liveness) (n : Name) : MetaM (Array (Use × Bool)) := do
  if let some r := (← live.cache.get)[n]? then
    if r.isNone then live.cycles.modify (·.insert n)
    return r.getD #[]
  let env ← getEnv
  let some info := env.find? n | return #[]
  let some value := computedValue? info | return #[]
  if kernelModule env n then return #[]
  live.cache.modify (·.insert n none)
  let r ← lambdaTelescope value fun xs body => do
    let (_, fvars, wholeFVars) ← collect live body
    let (_, named, _) ← collect live body (whole := true)
    xs.mapM fun x => do
      let proposition ← forallTelescopeReducing (← inferType x) fun _ b => pure b.isProp
      let isNamed := proposition || named.contains x.fvarId!
      if wholeFVars.contains x.fvarId! then return (Use.whole, isNamed)
      pure (if proposition || fvars.contains x.fvarId! then .used else .unused, isNamed)
  live.cache.modify (·.insert n (some r))
  return r

end

/-- The first refused constant a definition's value reaches, with the path to it. -/
def reachesRefused (live : Liveness) (refused : NameSet) (root : Name) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let some info := env.find? root | throwError "unknown root {root}"
  let some value := computedValue? info | return none
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  let mut seen : NameSet := {}
  for n in (← collect live value).1 do
    seen := seen.insert n
    parent := parent.insert n root
    queue := queue.push n
  let mut head := 0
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
    let some ci := env.find? n | continue
    let some v := computedValue? ci | continue
    -- Generated kernel code carries no refused symbol inside a proof; its plain constant set is exact enough.
    let next ← if kernelModule env n then pure v.getUsedConstantsAsSet else pure (← collect live v).1
    for m in next do
      unless seen.contains m do
        seen := seen.insert m
        parent := parent.insert m n
        queue := queue.push m
  return none

/-- Fail on the first definition of this module, or listed extra root, whose value reaches a refused symbol. -/
elab "refuse_in_cores " "[" names:ident,* "]" " with " "[" extra:ident,* "]" : command => do
  let mut refused : NameSet := {}
  for id in names.getElems do
    refused := refused.insert (← liftCoreM (realizeGlobalConstNoOverload id))
  let live ← Liveness.new
  let mut roots : Array Name := #[]
  for (n, ci) in (← getEnv).constants.map₂ do
    if (computedValue? ci).isSome then roots := roots.push n
  for id in extra.getElems do
    roots := roots.push (← liftCoreM (realizeGlobalConstNoOverload id))
  for n in roots do
    let some ci := (← getEnv).find? n | throwError "unknown root {n}"
    let predicate ← liftTermElabM <| forallTelescopeReducing ci.type fun _ body => pure body.isProp
    let forRoot := if predicate then refused else specificationFields.foldl (fun s (st, f) =>
      [f, `rec, `casesOn, `recOn, `brecOn].foldl (fun s g => s.insert (st ++ g)) s) refused
    if let some path ← liftTermElabM (reachesRefused live forRoot n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  let skipped := (← live.skipped.get).toList.map (fun (c, i) => s!"{c}#{i}") |>.mergeSort (· ≤ ·)
  let cycles := (← live.cycles.get).toList
  logInfo m!"{roots.size} definitions reach no refused symbol; unused arguments skipped: {skipped}; cycles: {cycles}"

end Leap.Host.Refused
