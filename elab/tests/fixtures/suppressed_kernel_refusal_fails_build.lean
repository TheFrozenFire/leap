import Lean.Elab.Tactic.BuiltinTactic

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let ty := mkApp2 (mkConst ``sorryAx [levelOne]) (mkSort levelZero) (mkConst ``true)
  addDecl (.thmDecl {
    name := `badSuppressedKernelRefusal
    levelParams := []
    type := ty
    value := mkConst ``Nat.zero
  })
