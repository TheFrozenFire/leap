module
public import CompPoly.Data.Bytes.Bias
public meta import Lean.Meta.CongrTheorems
public section

/-! A module that imports one whose theorem's proof realized `Function.Involutive.toPerm.congr_simp` does not load
that private realization: Lean's `getModuleIdxFor?` has no module for it, so the module realizes the theorem itself
and records its argument kinds (`congrKindsExt`), from Lean code and from `simp`. -/

open Lean Meta in
run_meta do
  let some thm ← mkCongrSimpForConst? ``Function.Involutive.toPerm [levelOne] | throwError "no congruence theorem"
  logInfo m!"{thm.argKinds}"

theorem privateCongrImporter {α : Type} (f g : α → α) (h : Function.Involutive f) (e : f = g) :
    Function.Involutive.toPerm f h = Function.Involutive.toPerm g (e ▸ h) := by
  simp only [e]
