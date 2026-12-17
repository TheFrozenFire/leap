module
public meta import CompPoly.Bivariate.Bytes
public import CompPoly.Bivariate.Bytes
public section

open Lean Elab Command

add_eqns_tag "downstream-string-entry"

elab "check_eqns_tags" : command => do
  let tags := eqnsAttribute.getState (← getEnv)
  unless tags.contains "user-string-entry" && tags.contains "downstream-string-entry" do
    throwError "missing custom eqnsAttribute tags: {tags}"

check_eqns_tags

theorem use_custom_eqn (n : Nat) : myCustomFn n = 1 + n := by
  simp [myCustomFn]
