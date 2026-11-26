module
public meta import Lean.Elab.ElabRules
public section

open Lean Elab

/-! A nested synthesis scope sees only the synthetic metavariables it creates, even when a native operation restores a metavariable context saved outside the scope. -/

elab "synthesis_scope_zero " n:term : term => do
  let e ← Term.elabTerm n none
  let outer ← getMCtx
  let _ ← Term.withSynthesize do
    let _ ← Meta.mkFreshExprMVar (mkConst ``Nat)
    setMCtx outer
    let _ ← Meta.synthInstance (← Term.elabTerm (← `(Inhabited Nat)) none)
    let _ ← Term.elabTerm (← `((0 : Nat))) none
  unless (← Meta.isDefEq (← Meta.inferType e) (mkConst ``Int)) do
    throwError "the outer numeral was synthesized inside the scope"
  return e

def scopedNumeral : Int := synthesis_scope_zero 0
