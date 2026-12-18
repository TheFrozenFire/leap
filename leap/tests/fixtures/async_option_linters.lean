module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

/-! Without `Elab.async`, a command's linters run in place, before the snapshot tasks of the theorems it elaborates
under `set_option Elab.async true in` are done: they see their proofs' info trees as `elabAsync`'s holes, and report
before the proofs' messages. -/

set_option Elab.async false

set_option Elab.async true in
theorem asyncOptionHole (h : True) : True := by exact h

set_option Elab.async true in
theorem asyncOptionOrder (h : True) : True := by
  run_tac do Lean.logWarning "proof"
  trivial

set_option Elab.async true in
theorem asyncOptionFrozen (h : True) (b : Bool) : True := match b with | true => h | false => h

/--
warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
set_option Elab.async true in
theorem asyncOptionGuard (h : True) : True := by exact h
