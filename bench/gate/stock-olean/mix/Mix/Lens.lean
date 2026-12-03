import Mix.A

/-! Taken: a closure of `lenA`, which its compiled code makes of the boxed form of `lenA`'s reduced-arity form. -/

def lenFns : List (List Nat → Nat) := [fun ys => lenA ys]
