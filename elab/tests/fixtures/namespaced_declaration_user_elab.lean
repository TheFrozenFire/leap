import Mathlib.Tactic.SuppressCompilation

/-! A dependency's command elaborator of declarations, here `suppress_compilation`'s local one, gets a declaration
named `A.b` as Lean's `expandNamespacedDeclaration` gives it: `b` inside `namespace A`, where `A`'s names resolve
unqualified, and the local attributes it gives stay past the namespace's end. -/

suppress_compilation

namespace NamespacedUserElab
def base : Nat := 1
end NamespacedUserElab

def NamespacedUserElab.Inner.derived : Nat := base + 1

instance NamespacedUserElab.instInhabitedBase : Inhabited Nat := ⟨base⟩

theorem NamespacedUserElab.derived_eq : Inner.derived = 2 := rfl

example : NamespacedUserElab.Inner.derived = 2 := NamespacedUserElab.derived_eq

@[local simp] def NamespacedUserElab.two : Nat := base + 1

example : NamespacedUserElab.two = 2 := by simp [NamespacedUserElab.base]
