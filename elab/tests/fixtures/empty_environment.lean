import Lean
open Lean

/-- info: (true, (false, Prop)) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  let (_, s) ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
  let ty ← Prod.fst <$> (Meta.MetaM.run' (Meta.inferType (mkConst `leapP))).toIO ctx { env := s.env }
  IO.println (s.env.contains `leapP, s.env.contains ``Nat, ty)

/-- info: (true, Type) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  let (_, s) ← (addDecl (.axiomDecl { name := `Nat, levelParams := [], type := .sort 1, isUnsafe := false })).toIO ctx { env }
  let ty ← Prod.fst <$> (Meta.MetaM.run' (Meta.inferType (mkConst `Nat))).toIO ctx { env := s.env }
  IO.println (s.env.contains `Nat, ty)
