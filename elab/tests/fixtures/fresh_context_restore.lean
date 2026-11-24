module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Parallel
public section

open Lean Meta Elab Tactic

/-! Lean code runs a `MetaM` on a fresh metavariable context, as LazyDiscrTree's indexer and realizations do, around a
task that closes the goal (`TacticM.par`, as `try?` runs its suggestions) and a restore of the task's state: the goal
stays closed. -/

opaque freshContextProp : Prop
axiom freshContextHolds : freshContextProp

meta def freshContextMeta : TacticM Unit := do
  let env ← getEnv
  let ctx ← readThe Core.Context
  let (child, ngen) := (← getNGen).mkChild
  setNGen ngen
  let run : MetaM Unit := do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    discard <| isDefEq m (mkNatLit 1)
  discard <| ((run.run {} {}).run ctx { env, ngen := child }).toBaseIO

meta def closeInTask : TacticM (List (Except Exception (Unit × Tactic.SavedState))) :=
  TacticM.par [do evalTactic (← `(tactic| exact freshContextHolds))]

elab "fresh_context_then_task" : tactic => do
  freshContextMeta
  if let [.ok (_, s)] ← closeInTask then s.restore

elab "task_then_fresh_context" : tactic => do
  let results ← closeInTask
  freshContextMeta
  if let [.ok (_, s)] := results then s.restore

elab "fresh_context_between_save_and_restore" : tactic => do
  evalTactic (← `(tactic| exact freshContextHolds))
  let s ← saveState
  freshContextMeta
  s.restore

theorem freshContextThenTask : freshContextProp := by fresh_context_then_task

theorem taskThenFreshContext : freshContextProp := by task_then_fresh_context

theorem freshContextBetweenSaveAndRestore : freshContextProp := by fresh_context_between_save_and_restore
