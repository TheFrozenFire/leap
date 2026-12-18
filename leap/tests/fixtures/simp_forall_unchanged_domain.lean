import Lean

/-! `simp_forall` must drop `rd.proof` when `rd.expr == d`; otherwise wrapping `Eq.substr h₁ a`
around the binder re-triggers simplification of the same domain in `visitPostContinue`. -/

open Lean Meta

opaque MyPred : Prop

simproc myPredId (MyPred) := fun e =>
  return .done { expr := e, proof? := some (← mkEqRefl e) }

theorem simpForallUnchangedDomain (Q : MyPred → Prop) (h : ∀ p : MyPred, Q p) :
    ∀ p : MyPred, Q p ∧ True := by
  simp only [myPredId, and_true]
  exact h
