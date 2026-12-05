import Layered.Nbe.Judgments

/-!
# Derivations under a different `known` table

Every rule of `Derives` that does not read `World.known` holds unchanged when the table is replaced.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

open Lean Elab Tactic Meta in
/-- Close an induction case on `Derives` by its own constructor, discharging side conditions by assumption. -/
elab "same_ctor" : tactic => do
  let g ← getMainGoal
  let tag := (← g.getTag).eraseMacroScopes
  let some last := tag.components.getLast? | throwError "no case tag"
  let c := mkIdent (``Derives ++ last)
  evalTactic (← `(tactic| (apply $c <;> assumption)))

open Lean Elab Tactic Meta in
elab "log_tag" : tactic => do logInfo m!"OPEN {(← (← getMainGoal).getTag).eraseMacroScopes}"

open Lean Elab Tactic Meta in
/-- Apply the case's own constructor, close what assumption closes, and log the rest. -/
elab "probe_ctor" : tactic => do
  let g ← getMainGoal
  let tag := (← g.getTag).eraseMacroScopes
  let some last := tag.components.getLast? | throwError "no case tag"
  let c := mkIdent (``Derives ++ last)
  evalTactic (← `(tactic| apply $c))
  evalTactic (← `(tactic| all_goals (try assumption)))
  for g' in ← getGoals do
    logInfo m!"NEED {last}: {← g'.getType}"
  evalTactic (← `(tactic| all_goals sorry))

theorem Derives.known_transport_probe {W : World} {k' : nbe.Known} {Δ : Ctx} {J : Form}
    (h : Derives W Δ J) : Derives { W with known := k' } Δ J := by
  induction h
  all_goals first | same_ctor | skip
  all_goals (first | probe_ctor | (log_tag; sorry))

end Layered.Nbe
