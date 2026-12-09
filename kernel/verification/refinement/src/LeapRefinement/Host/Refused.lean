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
* the source of an `Equation` and the `original` of an `ArmEquation`: those fields are the specification the core is
  proved against, not part of the core.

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

/-- How many leading arguments of an application of `n` are its inductive type's parameters. -/
def parameterArgs (env : Environment) (n : Name) : Nat :=
  match env.find? n with
  | some (.ctorInfo c) => c.numParams
  | some (.recInfo r) => r.numParams
  | _ => match env.getProjectionFnInfo? n with
    | some info => info.numParams
    | none => 0

/-- The constants a value names, outside proofs, non-propositional types, type parameters and specification fields. -/
partial def namedConstants (e : Expr) : MetaM NameSet := do
  let found ← IO.mkRef ({} : NameSet)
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
    | .const n _ => found.modify (·.insert n)
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      visit fn
      let (params, skipped) := match fn with
        | .const n _ => (parameterArgs env n, specification.get? n)
        | _ => (0, none)
      for h : i in [params:args.size] do
        unless skipped == some i do visit args[i]
    | .lam n t b bi | .forallE n t b bi =>
      visit t
      withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ =>
      visit t; visit v
      withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => pure ()
  visit e
  found.get

/-- The value of a definition or opaque constant. -/
def computedValue? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- The first refused constant a definition's value reaches, with the path to it. -/
def reachesRefused (refused : NameSet) (root : Name) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let some info := env.find? root | throwError "unknown root {root}"
  let some value := computedValue? info | return none
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  let mut seen : NameSet := {}
  for n in ← namedConstants value do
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
    let next ← if (env.getModuleIdxFor? n).any fun i =>
        (env.allImportedModuleNames[i.toNat]!).getRoot ∈ [`Kernel, `KernelModel] then
      pure v.getUsedConstantsAsSet
    else namedConstants v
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
  let mut roots : Array Name := #[]
  for (n, ci) in (← getEnv).constants.map₂ do
    if (computedValue? ci).isSome then roots := roots.push n
  for id in extra.getElems do
    roots := roots.push (← liftCoreM (realizeGlobalConstNoOverload id))
  for n in roots do
    if let some path ← liftTermElabM (reachesRefused refused n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  logInfo m!"{roots.size} definitions reach no refused symbol"

end Leap.Host.Refused
