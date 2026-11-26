/-! An explicit argument left out before a named one becomes an eta argument whose local the named argument's value
cannot capture: `(b := p)` is the outer `p`, not the eta argument for the parameter `p`
(`Mathlib.Geometry.Convex.ConvexSpace.AffineSpace`'s `iConvexComb_eq_affineCombination`). -/

theorem two (p : Nat → Nat) (b : Nat) : p b = p b := rfl

example (p : Nat) : True := by
  have h := two (b := p)
  exact trivial

example (p : Nat) : ∀ q : Nat → Nat, q p = q p := two (b := p)
