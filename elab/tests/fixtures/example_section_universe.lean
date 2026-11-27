module

/-! An example elaborates the section variables in the scope's universe names (`runTermElabM`): `u` of `universe u`
is known to `variable {α : Type u}`. -/

universe u

variable {α : Type u}

theorem sectionUniverseProbe (a : α) : a = a := rfl

example {G : Type} (g : G) : g = g := rfl
