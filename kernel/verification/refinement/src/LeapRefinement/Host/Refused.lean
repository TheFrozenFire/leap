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

/-- Fail on the first constant of this module, or listed extra root, whose closure reaches a refused symbol. -/
elab "refuse_in_cores " "[" names:ident,* "]" " with " "[" extra:ident,* "]" : command => do
  let mut refused : NameSet := {}
  for id in names.getElems do
    refused := refused.insert (← liftCoreM (realizeGlobalConstNoOverload id))
  let mut roots : Array Name := #[]
  for (n, _) in (← getEnv).constants.map₂ do
    roots := roots.push n
  for id in extra.getElems do
    roots := roots.push (← liftCoreM (realizeGlobalConstNoOverload id))
  let safe ← IO.mkRef ({} : NameSet)
  for n in roots do
    if let some path ← liftTermElabM (reachesRefused refused safe n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  logInfo m!"{roots.size} constants reach no refused symbol"

end Leap.Host.Refused
