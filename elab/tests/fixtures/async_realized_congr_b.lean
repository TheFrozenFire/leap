module
public import CompPoly.Data.Bytes.Bias
public meta import Lean.Meta.CongrTheorems
public section

/-! An importer of the module whose theorem's proof realized `Function.Involutive.toPerm.congr_simp` finds the
theorem with its argument kinds (`mkCongrSimpForConst?` reads `congrKindsExt`). -/

open Lean Meta in
run_meta do
  let some thm ← mkCongrSimpForConst? ``Function.Involutive.toPerm [Level.one] | throwError "no congruence theorem"
  logInfo m!"{thm.type}"
