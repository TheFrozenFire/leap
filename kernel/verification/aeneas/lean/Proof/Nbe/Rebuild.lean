import Lean

open Lean Elab Tactic Meta

namespace Kernel.Proof.Nbe

/-- In a case of an induction over an inductive family, apply the
constructor of family `fam` that the case is named after. -/
elab "apply_case_rule " fam:ident : tactic => do
  let famName ← realizeGlobalConstNoOverloadWithInfo fam
  let tag := (← getMainTag).eraseMacroScopes
  let some last := tag.components.getLast? | throwError "apply_case_rule: untagged goal"
  let ctor := famName ++ last
  unless (← getEnv).contains ctor do
    throwError "apply_case_rule: {ctor} is not a constructor of {famName}"
  evalTactic (← `(tactic| apply $(mkIdent ctor)))

/-- Close the goal with some hypothesis applied to the given arguments. -/
elab "apply_hyp_to" ts:(ppSpace colGt term:max)* : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      withoutRecover <| evalTactic (← `(tactic| exact $h $ts*))
      return
    catch _ => saved.restore
  throwError "apply_hyp_to: no hypothesis applies"

end Kernel.Proof.Nbe
