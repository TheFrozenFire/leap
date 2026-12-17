/-! `simp` builds the congruence proof of an argument applied beyond the function's parameters in its caller's
configuration, where the function's type, headed by a let variable the simp set does not name, unfolds to a `∀`, as
Lean's `simpAppUsingCongr` does outside `withSimpMetaConfig`. -/

def letFamilyConst (F : Nat → Type) (v : F 3) : Nat → F 3 := fun _ => v

theorem letFamilyConst_eq (F : Nat → Type) (v : F 3) : letFamilyConst F v = fun _ => v :=
  funext fun _ => rfl

theorem letFamilyCongr (v : Fin 3 → Nat) (j : Fin 3) : True := by
  let F : Nat → Type := fun n => Fin n → Nat
  have : letFamilyConst F v 7 j = v j := by
    simp only [letFamilyConst_eq]
  trivial
