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

/-- Declare axiom `n : ty` in `env`. -/
def leapAdd (env : Environment) (n : Name) (ty : Expr) : IO Environment := do
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  let (_, s) ← (addDecl (.axiomDecl { name := n, levelParams := [], type := ty, isUnsafe := false })).toIO ctx { env }
  return s.env

/-- The type of constant `n` in `env`. -/
def leapType (env : Environment) (n : Name) : IO Expr := do
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  Prod.fst <$> (Meta.MetaM.run' (Meta.inferType (mkConst n))).toIO ctx { env }

/-- info: (Type, (Prop, Type.{1})) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let a ← leapAdd env `Nat (.sort 1)
  let b ← leapAdd env `Nat (.sort 0)
  let c ← leapAdd (← mkEmptyEnvironment) `Nat (.sort 2)
  IO.println (← leapType a `Nat, ← leapType b `Nat, ← leapType c `Nat)

axiom leapQ : Prop

/-- info: (Type, false) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← leapAdd (← mkEmptyEnvironment) `leapQ (.sort 1)
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  let bad := Declaration.thmDecl { name := `leapBad, levelParams := [], type := .sort 0, value := .sort 0 }
  let accepted ← try
      let _ ← (addDecl bad).toIO ctx { env }
      pure true
    catch _ => pure false
  IO.println (← leapType env `leapQ, accepted)

theorem leapQ_self : leapQ → leapQ := id

/-- info: (true, Nat) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let env ← leapAdd env `leapN (mkConst ``Nat)
  IO.println (env.contains ``Nat, ← leapType env `leapN)

/-- info: (true, (true, true)) -/
#guard_msgs in
#eval show IO Unit from do
  let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
  let u := Level.param `u
  let eqTy := mkForall `α .implicit (mkSort u) (mkForall `a .default (.bvar 0) (mkForall `b .default (.bvar 1) (mkSort 0)))
  let reflTy := mkForall `α .implicit (mkSort u) (mkForall `a .default (.bvar 0) (mkApp3 (mkConst `Eq [u]) (.bvar 1) (.bvar 0) (.bvar 0)))
  let eqDecl := Declaration.inductDecl [`u] 2 [{ name := `Eq, type := eqTy, ctors := [{ name := `Eq.refl, type := reflTy }] }] false
  let (_, s) ← (addDecl eqDecl).toIO ctx { env := (← mkEmptyEnvironment) }
  let (_, s) ← (addDecl .quotDecl).toIO ctx { env := s.env }
  IO.println (s.env.contains `Quot, s.env.contains `Quot.lift, s.env.contains `Quot.ind)
