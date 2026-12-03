import Base

/-! Taken: its compiled code calls `lenB._redArg`, the reduced-arity form of the dependency set's `lenB`. -/

def useLenB (xs : List Nat) : Nat := lenB xs + 1
