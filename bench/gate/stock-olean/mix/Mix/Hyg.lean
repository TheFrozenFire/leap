import Mix.A

/-! Taken: its compiled code calls `hygLen._redArg._@.Mix.A.…._hyg.N`, the reduced-arity form of `Mix.A`'s definition of
a hygienic name, an auxiliary one, which is stock's: of the same type and value in stock's build of `Mix.A`. -/

def useHyg (xs : List Nat) : Nat := hygCount xs + 1
