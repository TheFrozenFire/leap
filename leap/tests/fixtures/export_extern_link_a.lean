/-! Imported `@[export]` symbol resolved by dynamically linked `@[extern]` in a downstream module. -/

@[export leap_test_export_add_one]
def exportedAddOne (n : Nat) : Nat := n + 1
