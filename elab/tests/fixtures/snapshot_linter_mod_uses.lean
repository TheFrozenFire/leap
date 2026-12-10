module
public meta import Lean
public import CompPoly.Data.Bytes.Bias
import all Lean.ExtraModUses
open Lean Meta Elab Command

meta def hasSeedUse : CoreM Bool := do
  return (extraModUses.getEntries (asyncMode := .local) (← getEnv)).any (·.module == `CompPoly.Data.Bytes.Bias)

meta def useSeed : MetaM Unit := do
  let input := mkApp (mkConst `snapshotSimpFn) (mkNatLit 0)
  let (r, _) ← simp input (← Simp.Context.mkDefault)
  unless r.expr == mkNatLit 0 && (← hasSeedUse) do
    throwError "expected simp to use Seed in its current environment"

elab (name := probeDetached) "#probe_detached" : command => pure ()

#eval (addLinter { name := `probeEnvironment, run := fun stx => do
  if stx.isOfKind ``probeDetached then
    let ctx : ContextInfo := { env := ← getEnv, fileMap := ← getFileMap, ngen := {} }
    ctx.runMetaM {} useSeed
    logInfo "simp ran in the detached environment" } : IO Unit)

#probe_detached

run_meta do
  if ← hasSeedUse then
    throwError "the detached simp record escaped"
  useSeed
  unless ← hasSeedUse do
    throwError "the retained simp record disappeared"
