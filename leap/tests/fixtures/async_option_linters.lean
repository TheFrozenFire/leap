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
