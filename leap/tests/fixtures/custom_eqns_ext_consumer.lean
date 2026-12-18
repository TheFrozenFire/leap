module

public meta import CompPoly.EqnsExt.Def
public meta import CompPoly.EqnsExt.Producer
public import CompPoly.EqnsExt.Producer

public section

add_eqns_tag "downstream-string-entry"

check_eqns_tags

theorem use_custom_eqn_rw (n : Nat) : myCustomFn n = 1 + n := by
  rw [myCustomFn]

theorem use_custom_eqn_simp (n : Nat) : myCustomFn n = 1 + n := by
  simp [myCustomFn]
