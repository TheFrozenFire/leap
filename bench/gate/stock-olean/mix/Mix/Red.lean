import Mix.A

/-! Taken: its compiled code calls `lenA._redArg`, the reduced-arity form of `Mix.A`'s `lenA`, at leap's interface. -/

def useLen (xs : List Nat) : Nat := lenA xs + 1
