module

public import Mix.ModA

/-! Taken: a `module` that imports `Mix.ModA` at the exported level, so its view of `Mix.ModA`'s IR is bodiless externs,
and calls `boxMap._redArg`, whose kept parameters leap's own IR of `Mix.ModA` shows. -/

public def useBox (s : Box Nat) : Box Nat := boxMap (· + 1) s
