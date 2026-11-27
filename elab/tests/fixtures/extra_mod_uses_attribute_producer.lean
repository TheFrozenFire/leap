module

public import Mathlib.Tactic.Attr.Register

/-! Gives `functor_norm` to `Nat.add_zero`, a declaration of another module: an indirect module use. -/

attribute [functor_norm] Nat.add_zero
