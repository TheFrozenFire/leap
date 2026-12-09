module

public meta import Lean

/-!
# Symbols no generated core may call

`refuse_in_cores [s₁, …] in [d₁, …]` checks each definition `dⱼ`: no constant its value reaches, through the values
of the definitions it names, is one of the `sᵢ`. Proofs, the propositions they prove, and theorems are
skipped: a `Factors` proof names the source function its core replaces. A body core that lifts a source function reaching a refused symbol
therefore fails here: such a symbol is reached only through a wired host site. `gen-host-graph.py` emits the command
with its `REFUSED` set over every body it generates and every source function an arm equation lifts.
-/

public meta section

open Lean Elab Command Meta

namespace Leap.Host.Refused

/-- The constants a value names outside its proof subterms and the propositions they prove. -/
partial def namedConstants (e : Expr) : MetaM NameSet := do
  let found ← IO.mkRef ({} : NameSet)
  let rec visit (e : Expr) : MetaM Unit := do
    if ← (try (return (← isProof e) || (← isProp e)) catch _ => pure false) then return
    match e with
    | .const n _ => found.modify (·.insert n)
    | .app f a => visit f; visit a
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

/-- The first refused constant a definition's value reaches, with the path to it. -/
def reachesRefused (refused : NameSet) (root : Name) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let some info := env.find? root | return none
  let some value := info.value? (allowOpaque := true) | return none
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
    -- Generated kernel code carries no refused symbol inside a proof; its plain constant set is exact enough.
    let next ← match ci with
      | .defnInfo d =>
        if (env.getModuleIdxFor? n).any fun i =>
            (env.allImportedModuleNames[i.toNat]!).getRoot ∈ [`Kernel, `KernelModel] then
          pure d.value.getUsedConstantsAsSet
        else namedConstants d.value
      | _ => pure {}
    for m in next do
      unless seen.contains m do
        seen := seen.insert m
        parent := parent.insert m n
        queue := queue.push m
  return none

/-- Fail on the first listed definition whose value reaches a refused symbol. -/
elab "refuse_in_cores " "[" names:ident,* "]" " in " "[" roots:ident,* "]" : command => do
  let mut refused : NameSet := {}
  for id in names.getElems do
    refused := refused.insert (← liftCoreM (realizeGlobalConstNoOverload id))
  for id in roots.getElems do
    let n ← liftCoreM (realizeGlobalConstNoOverload id)
    if let some path ← liftTermElabM (reachesRefused refused n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  logInfo m!"{roots.getElems.size} definitions reach no refused symbol"

end Leap.Host.Refused
