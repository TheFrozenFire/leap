import Mix.A

/-! Taken: its compiled code calls `Mix.A`'s `report`, a function in `IO`, and `emptyA._redArg`, which takes a single
`void` parameter, in full, passing `◾` for each `void`. -/

def useReport (n : Nat) : IO Unit := report (n + 1)

def emptyCount : Nat := (emptyA : Array Nat).size + (emptyA : Array String).size + 1
