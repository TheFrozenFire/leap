module

/-! An example elaborates the section variables in the scope's universe names (`runTermElabM`): `u` of `universe u`
is known to `variable {α : Type u}`, with the example's own auto-bound universes. -/

universe u

variable {α : Type u}

section Mul

variable [Mul α] (a b : α)

theorem sectionUniverseProbe : a * b = a * b := rfl

example {G} [Mul G] (g h : G) : g * h = g * h := rfl

end Mul
