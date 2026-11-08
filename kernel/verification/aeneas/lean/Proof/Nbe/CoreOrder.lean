import Proof.CoreBlock

open Aeneas Aeneas.Std Result Lean.Order
open Lean Elab Meta Command

/-- Expose the generated evaluator body's monotonicity and fixed-point equation. -/
elab "core_order_facts" : command => liftTermElabM do
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv)
      ``Kernel.nbe.Engine.under01Boolcongruent_stepclosure
    | throwError "expected the evaluator fixed point"
  let ci ← getConstInfo info.declNameNonRec
  let_expr Lean.Order.fix _ _ _ mono := ci.value!
    | throwError "expected a parameter-free fixed point"
  addDecl (.thmDecl {
    «name» := `Proof.Core.body_monotone
    levelParams := ci.levelParams
    type := ← mkAppM ``Lean.Order.monotone #[mkConst ``Proof.Core.body]
    value := mono })
  let eq ← mkAppM ``Lean.Order.fix_eq #[mono]
  addDecl (.thmDecl {
    «name» := `Proof.Core.functions_eq_body
    levelParams := ci.levelParams
    type := ← mkEq (mkConst ``Proof.Core.functions)
      (mkApp (mkConst ``Proof.Core.body) (mkConst ``Proof.Core.functions))
    value := eq })

core_order_facts

namespace Kernel.Proof.Nbe

unseal Result in
/-- A returning approximation has the same result in every larger computation. -/
theorem ok_of_le {α} {f g : Result α} {out : α} (h : f ⊑ g) (hf : f = ok out) :
    g = ok out := by
  subst f
  change Data.Coinductive.ITree.ret out ⊑ g at h
  have ht := (Data.Coinductive.ITree.le_unfold _ _).mp h
  rcases ht with h | ⟨r, h, hg⟩ | ⟨i, a, b, h, hg, hr⟩
  · exact (div_not_ok h.symm).elim
  · exact (Result.ok_injective h) ▸ hg
  · exact (vis_not_ok h.symm).elim

end Kernel.Proof.Nbe
