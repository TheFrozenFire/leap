import Lean.Elab.Tactic.BuiltinTactic
import Lean.Meta.Eval

open Lean Meta Elab Term

/-! `evalExpr` of a value of imported constants only adds its `_tmp` to the environment after import
(`Environment.importEnv?`) and goes back to the module's environment after. A realization the declaration replays
next, and the constants Lean code added before, are the module's: the declaration sees both, and the kernel checks
it. -/

def evalImportFn : Nat → Nat
  | 0 => 1
  | n + 1 => evalImportFn n + 1

theorem evalImportFn_zero : evalImportFn 0 = 1 := evalImportFn.eq_1

run_meta addDecl (.thmDecl { name := `evalImportAdded, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })

elab "eval_import_nat" : term => do
  let n ← unsafe Meta.evalExpr Nat (mkConst ``Nat) (mkNatLit 3)
  return mkNatLit n

theorem evalImportReplay : (eval_import_nat = 3) ∧ evalImportFn 0 = 1 ∧ True :=
  ⟨rfl, evalImportFn.eq_1, evalImportAdded⟩

theorem evalImportAfter : True := evalImportAdded
