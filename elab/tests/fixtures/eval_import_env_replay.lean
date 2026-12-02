import Lean.Elab.Tactic.BuiltinTactic
import Lean.Meta.Eval

open Lean Meta Elab Term

/-! `evalExpr` of a value of imported constants only adds its `_tmp` to the environment after import
(`Environment.importEnv?`) and goes back to the module's environment after. The equation lemma Lean code realized
before, which the declaration's native elaborator replays next, and the constant Lean code added before are the
module's: the declaration sees both, and the kernel checks it. -/

def evalImportFn : Nat → Nat
  | 0 => 1
  | n + 1 => evalImportFn n + 1

run_meta discard <| getEqnsFor? ``evalImportFn

run_meta addDecl (.thmDecl { name := `evalImportAdded, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })

elab "eval_import_nat" : term => do
  let n ← unsafe Meta.evalExpr Nat (mkConst ``Nat) (mkNatLit 3)
  return mkNatLit n

theorem evalImportReplay : (eval_import_nat = 3) ∧ evalImportFn 0 = 1 ∧ True :=
  ⟨rfl, evalImportFn.eq_1, evalImportAdded⟩

theorem evalImportAfter : True := evalImportAdded
