import Proof.Native.FixedReduction
import Proof.Native.FixedSharing
import Proof.Native.FixedLiterals
import Lean.Elab.Command

open Lean Meta Elab Command Term

namespace Kernel.Proof.Native

/-- Normalize a fixed model computation by proof-producing reduction and
record its successful result together with the kernel-checked equality.
Evaluation failure rejects the command; no VM result is trusted as a proof. -/
elab "checked_result " resultName:ident " := " callTerm:term : command => do
  liftTermElabM do
    let call ← elabTerm callTerm none
    synthesizeSyntheticMVarsNoPostponing
    let call ← instantiateMVars call
    let result ← checkedCbv call
    let reduced := result.getResultExpr call
    unless reduced.isAppOfArity ``Aeneas.Std.Result.ok 2 do
      throwError "fixed computation did not reduce to success: {reduced}"
    let declName := (← getCurrNamespace) ++ resultName.getId
    let value ← (shareFixedData declName reduced.appArg!).run' 0
    let type ← inferType value
    let proofName := declName.appendAfter "_eq"
    let proof ← match result with
      | .rfl .. => mkEqRefl call
      | .step _ proof .. => pure proof
    addDecl (.defnDecl ⟨⟨declName, [], type⟩, value, .regular 0, .safe, [declName]⟩)
    modifyEnv fun env => Lean.addNoncomputable env declName
    let rhs ← mkAppM ``Aeneas.Std.Result.ok #[mkConst declName]
    addDecl (.thmDecl ⟨⟨proofName, [], ← mkEq call rhs⟩, proof, [proofName]⟩)
    let axioms ← collectAxioms proofName
    for ax in axioms do
      if ax == ``sorryAx || ax == `Lean.ofReduceBool then
        throwError "fixed certificate uses forbidden proof axiom {ax}"

end Kernel.Proof.Native
