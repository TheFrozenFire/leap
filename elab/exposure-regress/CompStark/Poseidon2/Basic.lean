module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public def OwnershipFixture.publicBump (n : Nat) : Nat := n + 1
