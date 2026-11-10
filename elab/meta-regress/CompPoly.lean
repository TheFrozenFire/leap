/-
meta-regress.sh's file-build case, built in place of CompPoly's root module: a dependency's attribute runs its handler
through the meta layer (Mathlib's `eqns`, which `irreducible_def` applies), and an attribute Lean itself registers that
the elaborator has no case for (`extern`) is reported as not supported, never run.
-/
module

public import Mathlib.Tactic.IrreducibleDef

@[expose] public section
namespace LeapRegress

irreducible_def leapMax (n : Nat) : Nat := Nat.sub (Nat.pow 2 n) 1

@[extern "leap_regress_extern"] opaque leapExtern : Nat → Nat

end LeapRegress
end
