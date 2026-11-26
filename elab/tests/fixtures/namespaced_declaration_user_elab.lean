import CompPoly.Bivariate.Bytes

/-! A command elaborator of declarations a dependency declares, given locally as `suppress_compilation` gives its own,
gets a declaration named `A.b` as Lean's `expandNamespacedDeclaration` gives it: `b` inside `namespace A`, where `A`'s
names resolve unqualified -/

attribute [local command_elab Lean.Parser.Command.declaration] elabDefAsWritten

namespace NamespacedUserElab
def base : Nat := 1
end NamespacedUserElab

def NamespacedUserElab.Inner.derived : Nat := base + 1

theorem NamespacedUserElab.derived_eq : Inner.derived = 2 := rfl
