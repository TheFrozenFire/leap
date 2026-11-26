module
public meta import Lean.Elab.ElabRules
public section

open Lean Elab

/-! Lean's synthesis scope hides pending constraints made before it, including across native metavariable-context operations. -/

elab "synthesis_scope_pending" : term => do
  let α ← Meta.mkFreshTypeMVar
  let cls := mkApp2 (mkConst ``OfNat [Level.zero]) α (mkRawNatLit 0)
  let inst ← Meta.mkFreshExprMVar cls MetavarKind.synthetic
  Term.registerSyntheticMVarWithCurrRef inst.mvarId! (.typeClass none)
  let outer ← getMCtx
  let _ ← Term.withSynthesize do
    if !(← get).pendingMVars.isEmpty then
      throwError "outer pending work entered the synthesis scope"
    let _ ← Meta.mkFreshExprMVar (mkConst ``Nat)
    setMCtx outer
    let _ ← Meta.synthInstance (← Term.elabTerm (← `(Inhabited Nat)) none)
    let _ ← Term.elabTerm (← `((0 : Nat))) none
  unless (← Meta.isDefEq α (mkConst ``Int)) do
    throwError "the outer class goal was synthesized inside the scope"
  return ← Term.elabTerm (← `((0 : Int))) none

def scopedNumeral : Int := synthesis_scope_pending
