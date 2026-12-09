import Mix.A

/-! Taken: its compiled code calls the reduced-arity forms `lenA._redArg` and `pick._redArg` of `Mix.A`'s `lenA` and
`pick` in full, at stock's interface, which leap's IR of them takes. -/

def useLen (xs : List Nat) : Nat := lenA xs + 1

def usePick (k : UInt8) : String := pick "a" 7 k "b"
