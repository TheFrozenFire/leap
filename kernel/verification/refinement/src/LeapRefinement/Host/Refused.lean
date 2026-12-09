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
  primitive projection, is refused in every definition that is not a predicate: a specification predicate may name the
  source, a core may not touch it.
* an argument a definition's value does not use: one whose parameter occurs only in positions not followed. The
  `call` index of an `Implementation.read` and the `original` of a bind are such arguments. A parameter that is a
  proposition or returns one, every parameter of a definition without a readable value or of generated kernel code,
  arguments beyond the leading lambdas, and parameters on a cycle count as used. The command logs every skipped
  argument as `definition#position`.

An axiom's arguments are read whole, types and proofs included: `Classical.choice` turns its type argument into data.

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

/-- Which leading parameters of each definition its value uses, and the arguments skipped as unused. -/
structure Liveness where
  cache : IO.Ref (Std.HashMap Name (Array Bool))
  pending : IO.Ref NameSet
  skipped : IO.Ref (Std.HashSet (Name × Nat))

def Liveness.new : IO Liveness :=
  return { cache := ← IO.mkRef {}, pending := ← IO.mkRef {}, skipped := ← IO.mkRef {} }

mutual

/-- The constants and local variables a value names, outside proofs, non-propositional types, type parameters,
specification fields and the arguments a definition's value does not use. An axiom's arguments are read whole. -/
partial def collect (live : Liveness) (e : Expr) : MetaM (NameSet × FVarIdSet) := do
  let consts ← IO.mkRef ({} : NameSet)
  let fvars ← IO.mkRef ({} : FVarIdSet)
  let env ← getEnv
  let specification := specificationArgs env
  let rec visit (e : Expr) : MetaM Unit := do
    let skip ← try
        if ← isProof e then pure true
        else if ← isType e then pure !(← isProp e)
        else pure false
      catch _ => pure false
    if skip then return
    match e with
    | .const n _ => consts.modify (·.insert n)
    | .fvar x => fvars.modify (·.insert x)
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if let .const n _ := fn then
        if let some (.axiomInfo _) := env.find? n then
          consts.modify (·.insert n)
          for arg in args do
            consts.modify fun s => arg.getUsedConstants.foldl (·.insert ·) s
            fvars.modify fun s => (Lean.collectFVars {} arg).fvarIds.foldl (·.insert ·) s
          return
      visit fn
      let (params, skipped, used) ← match fn with
        | .const n _ => do pure (parameterArgs env n, specification.get? n, ← usedParams live n)
        | _ => pure (0, none, #[])
      for h : i in [params:args.size] do
        if skipped == some i then continue
        if used[i]? == some false then
          if let .const n _ := fn then live.skipped.modify (·.insert (n, i))
          continue
        visit args[i]
    | .lam n t b bi | .forallE n t b bi =>
      visit t
      withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ =>
      visit t; visit v
      withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b => visit b
    | .proj s i b =>
      for (struct, field) in specificationFields do
        if struct == s && (getStructureFields env s)[i]? == some field then
          consts.modify (·.insert (struct ++ field))
      visit b
    | _ => pure ()
  visit e
  return (← consts.get, ← fvars.get)

/-- For each leading lambda of a definition's value, whether the value uses it. A parameter that is a proposition
or returns one counts as used, as does every parameter of a definition being analysed (a cycle), of a definition
without a readable value, and of generated kernel code. -/
partial def usedParams (live : Liveness) (n : Name) : MetaM (Array Bool) := do
  if let some r := (← live.cache.get)[n]? then return r
  if (← live.pending.get).contains n then return #[]
  let env ← getEnv
  let some info := env.find? n | return #[]
  let some value := computedValue? info | return #[]
  if kernelModule env n then return #[]
  live.pending.modify (·.insert n)
  let r ← lambdaTelescope value fun xs body => do
    let (_, fvars) ← collect live body
    xs.mapM fun x => do
      let proposition ← forallTelescopeReducing (← inferType x) fun _ b => pure b.isProp
      pure (proposition || fvars.contains x.fvarId!)
  live.pending.modify (·.erase n)
  live.cache.modify (·.insert n r)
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
    let forRoot := if predicate then refused else specificationFields.foldl (fun s (st, f) => s.insert (st ++ f)) refused
    if let some path ← liftTermElabM (reachesRefused live forRoot n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  let skipped := (← live.skipped.get).toList.map (fun (c, i) => s!"{c}#{i}") |>.mergeSort (· ≤ ·)
  logInfo m!"{roots.size} definitions reach no refused symbol; unused arguments skipped: {skipped}"

end Leap.Host.Refused
