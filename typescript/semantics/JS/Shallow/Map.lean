import JS.Shallow.Construct

/-!
# Arrays of arrays by `map`

`new Array(n).fill(v).map(() => new Array(m).fill(w))` allocates an array of `n` new arrays, each
of `m` copies of `w`: `map` calls the arrow function once per element, and each call evaluates
the arrow's body in a new function environment record that binds nothing, in front of the
environment the arrow was created in.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.Array Builtins.Object

/-! ## Expressions in an environment record that binds nothing -/

/-- `evalP` reads the environment only by `lookupVar`. -/
theorem evalP_congr_env {s : State} {env env' : EnvLoc} (h : ∀ x, lookupVar s env x = lookupVar s env' x)
    (e : Expr) : evalP s env e = evalP s env' e := by
  induction e using evalP.induct <;> simp_all [evalP, mathBuiltin]

end JS.Shallow
