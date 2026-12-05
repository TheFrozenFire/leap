import Layered.Nbe.KnownTransport
import Layered.Nbe.LitModes
import Aesop

/-!
# Literal-free derivations under a different `known` table (probe)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

macro "lit_solve" : tactic => `(tactic| first
  | assumption
  | trivial
  | (simp only [LitInputs, LitOutputs, LitVal, LitHead, LitSpine, LitEnv] at *
     first
       | assumption
       | (aesop (config := { maxRuleApplications := 200, terminal := true })
           (add safe LitEnv.push, safe LitEnv.restricts, safe litEnv_empty))))

open Lean Elab Tactic Meta in
/-- Apply every induction hypothesis whose context and literal inputs `lit_solve` proves, in order, keeping
its outputs and derivation. -/
elab "lit_saturate" : tactic => do
  for _ in [0:3] do
    let g ← getMainGoal
    for decl in (← g.getDecl).lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let (_, _, body) ← forallMetaTelescopeReducing ty
      let some (_, rhs) := body.and? | continue
      unless rhs.isAppOf ``Derives do continue
      let stx ← Term.exprToSyntax decl.toExpr
      try
        evalTactic (← `(tactic| obtain ⟨_, _⟩ := $stx (by assumption) (by lit_solve)))
        evalTactic (← `(tactic| clear $(mkIdent decl.userName)))
      catch _ => pure ()

open Lean Elab Tactic Meta in
elab "log_open" : tactic => do
  for g' in ← getGoals do
    logInfo m!"OPEN {(← g'.getTag).eraseMacroScopes}"

end Layered.Nbe
