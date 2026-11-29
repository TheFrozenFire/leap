module
public import CompPoly.Data.Classes.LawfulBEq
public meta import Lean.Meta.CongrTheorems
public import Mathlib.Logic.Equiv.Basic
public section

/-! A module whose import closure has the module that realized `Function.Involutive.toPerm.congr_simp` only behind a
private import does not load it: Lean's `getModuleIdxFor?` has no module for the theorem, so the module realizes it
itself and records its argument kinds (`congrKindsExt`), from Lean code and from `simp`. -/

open Lean Meta in
run_meta do
  let some thm ← mkCongrSimpForConst? ``Function.Involutive.toPerm [Level.one] | throwError "no congruence theorem"
  logInfo m!"{thm.type}"

theorem privateImportCongrRoot {α : Type} (f g : α → α) (h : Function.Involutive f) (e : f = g) :
    Function.Involutive.toPerm f h = Function.Involutive.toPerm g (e ▸ h) := by
  simp only [e]

open Lean in
run_meta logInfo m!"imported: {((← getEnv).getModuleIdxFor? ``Function.Involutive.toPerm.congr_simp).isSome}"
