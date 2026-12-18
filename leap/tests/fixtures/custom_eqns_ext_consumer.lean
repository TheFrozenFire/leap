module

public meta import EqnsExt.Def
public meta import EqnsExt.Producer
public import EqnsExt.Producer

public section

add_eqns_tag "downstream-string-entry"

check_eqns_tags

theorem use_custom_eqn_rw (n : Nat) : myCustomFn n = 1 + n := by
  rw [myCustomFn]

theorem use_custom_eqn_simp (n : Nat) : myCustomFn n = 1 + n := by
  simp [myCustomFn]
