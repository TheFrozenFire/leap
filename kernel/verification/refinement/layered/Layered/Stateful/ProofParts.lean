import Lean

namespace Layered.Stateful.EvalPollSim.L014

open Lean Meta Elab

/-- Collect the unproved continuations of a structural proof segment. -/
meta structure ProofParts where
  steps : Option (IO.Ref Nat)
  deferred : IO.Ref (Array (Expr × Expr))

/-- Advance one structural solver step when the current segment still has work to do. -/
meta def ProofParts.takeStep (parts : ProofParts) : BaseIO Bool := do
  let some steps := parts.steps | return true
  let count ← steps.get
  if count == 0 then return false
  steps.set (count - 1)
  return true

/-- Generalize a continuation over its local run and call hypotheses. Stable binder names allow
resuming the proof with a fresh local context in a later declaration. -/
meta def ProofParts.defer (parts : ProofParts) (names : Array (FVarId × Name))
    (goal : MVarId) : MetaM Unit := goal.withContext do
  let mut lctx ← getLCtx
  for (id, binderName) in names do
    lctx := lctx.setUserName id binderName
  let ty ← withLCtx lctx (← getLocalInstances) do
    instantiateMVars (← mkForallFVars lctx.getFVars (← goal.getType))
  let args := lctx.foldl (init := #[]) fun args decl =>
    if decl.isLet then args else args.push decl.toExpr
  let premise := mkFVar (← mkFreshFVarId)
  parts.deferred.modify (·.push (premise, ty))
  goal.assign (mkAppN premise args)

/-- Add one checked implication lemma, or finish the public theorem by discharging all
remaining continuation premises. The premises precede the original theorem type. -/
meta def assembleProofParts (theoremName : Name) (steps : Option Nat)
    (start : ProofParts → TermElabM (Expr × Expr))
    (resume : ProofParts → Expr → TermElabM Expr) : TermElabM Unit := do
  let env ← getEnv
  let partName := fun i => mkPrivateName env (.num (theoremName ++ `proofPart) i)
  let mut part := 0
  while env.contains (partName part) do part := part + 1
  let stepsRef ← steps.mapM fun count => return ← IO.mkRef count
  let parts : ProofParts := ⟨stepsRef, ← IO.mkRef #[]⟩
  let (target, proof) ← if part == 0 then start parts else do
    let prev := partName (part - 1)
    let mut ty := (← getConstInfo prev).type
    let mut body := mkConst prev
    while ty.isForall && ty.bindingName! == `continuation do
      let premise := ty.bindingDomain!
      let arg ← if let some count := stepsRef then
        if (← count.get) == 0 then do
          let hole := mkFVar (← mkFreshFVarId)
          parts.deferred.modify (·.push (hole, premise))
          pure hole
        else resume parts premise
      else resume parts premise
      body := mkApp body arg
      ty := ty.bindingBody!
    pure (ty, body)
  let deferred ← parts.deferred.get
  if steps.isSome == deferred.isEmpty then
    throwError "{theoremName}: unexpected continuation count {deferred.size}"
  let mut type := target
  let mut value := proof.abstract (deferred.map Prod.fst)
  for (_, ty) in deferred.reverse do
    type := mkForall `continuation .implicit ty type
    value := mkLambda `continuation .implicit ty value
  if type.hasMVar || value.hasMVar then
    throwError "{theoremName}: open metavariables in the proof segment"
  addDecl (.thmDecl {
    «name» := if deferred.isEmpty then theoremName else partName part,
    levelParams := [], type, value
  })

end Layered.Stateful.EvalPollSim.L014
