import Proof.Native.FixedReduction
import Proof.Native.FixedLoaderSharing
import Proof.Native.FixedLoaderStrings

open Aeneas Aeneas.Std Result

attribute [-cbvSimprocAttr] Kernel.Proof.Native.FixedEval.resultBind

namespace Kernel.Proof.Native.FixedEval

/-- A successful action can be substituted into its continuation without
normalizing the continuation or its unused branches. -/
theorem bind_step {α β : Type} (before : Result α) (value : α) (next : α → Result β)
    (h : before = ok value) : Aeneas.Std.bind before next = next value := by
  rw [h, bind_ok]

open Lean Meta in
/-- Checked action results shared by successive fixed records in one module. -/
initialize checkedActions : EnvExtension (Std.HashMap Expr (Expr × Expr)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

open Lean Meta Sym Sym.Simp in
/-- Evaluate the action before a monadic continuation. The returned equality
uses only congruence and `bind_ok`, so unused branches and continuations need
not be normalized to construct a fixed-data certificate. -/
cbv_simproc ↓ sharedResultBind (@Aeneas.Std.bind _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let action := args[2]!
  let next := args[3]!
  let (reduced, proof) ← match checkedActions.getState (← getEnv) |>.get? action with
    | some pair => pure pair
    | none => do
      let reduction ← Lean.Meta.Sym.Simp.simp action
      let normalized ← canonicalizeFixedScalars (reduction.getResultExpr action)
      let dataName ← freshFixedDataName `_fixedActionData
      let reduced ← exposeFixedControl (← (shareLoaderData dataName normalized).run' 0)
      let proof ← match reduction with
        | .rfl .. => Lean.Meta.mkEqRefl action
        | .step _ proof .. => pure proof
      unless action.hasFVar || action.hasMVar || action.hasLooseBVars ||
          proof.hasFVar || proof.hasMVar || proof.hasLooseBVars do
        modifyEnv fun env => checkedActions.modifyState env (·.insert action (reduced, proof))
      pure (reduced, proof)
  if reduced.isAppOfArity ``Aeneas.Std.Result.ok 2 then
    let value := reduced.appArg!
    let proof := mkAppN (mkConst ``bind_step) #[args[0]!, args[1]!, action, value, next, proof]
    return .step (mkApp next value) proof
  else
    let proof := mkAppN (mkConst ``bind_left) #[args[0]!, args[1]!, action, reduced, next, proof]
    return .step (e.setArg 2 reduced) proof (done := true)

end Kernel.Proof.Native.FixedEval
