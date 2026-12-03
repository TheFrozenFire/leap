import Base

/-! Refused: its compiled code calls `lenB._redArg`, which leap's compiler made in the dependency set's `Base`. -/

def useLenB (xs : List Nat) : Nat := lenB xs + 1
