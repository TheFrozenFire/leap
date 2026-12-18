module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

/-! `#guard_msgs` runs its command's linters itself, in place without `Elab.async`: the proof of a theorem its command
elaborates under `set_option Elab.async true in` is still a hole to them, so its unused binder is reported and the
empty guard fails, as stock's. -/

set_option Elab.async false

#guard_msgs in
set_option Elab.async true in
theorem asyncOptionGuard (h : True) : True := by exact h
