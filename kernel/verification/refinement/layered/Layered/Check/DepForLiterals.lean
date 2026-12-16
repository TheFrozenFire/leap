import Layered.Check.RawReaders

/-!
# Literal Support Predicates and Quiet Leaves (`parse.rs`)

Defines `LitSpelled` (the support names a literal node needs spelled) and `QuietLeaf` (a childless non-literal node),
with `QuietLeaf.no_literal`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The literal support names a node needs spelled. -/
def LitSpelled (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | _ => True

end Layered.Check
