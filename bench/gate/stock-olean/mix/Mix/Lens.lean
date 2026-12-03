import Mix.A

/-! A closure of `lenA`: its compiled code applies `lenA`'s reduced-arity form in part, whose arity no partial
application shows. Refused. -/

def lenFns : List (List Nat → Nat) := [fun ys => lenA ys]
