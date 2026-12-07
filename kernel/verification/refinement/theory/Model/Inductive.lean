module

public import Model.Pred

/-!
# Inductive block arm interface (milestone 1c)

Data type `BlockDecl`, and the encapsulated inductive-block boundary (`BlockRows`, `BlockCheckEv`,
`extendBlock`, `extendBlock_rows`). In milestone 1a, `BlockRows` and `BlockCheckEv` are unexposed
and uninhabited; milestone 1c replaces this file's bodies without changing `Model.Step`.
-/

namespace Model

open Metalean Metalean.Checker.Value

/-- A submitted inductive block (parameters count and type declarations). -/
public structure BlockDecl where
  params : Nat
  types : List IndDecl
  deriving DecidableEq, Repr

/-- The layout of an accepted block: which rows it installs (syntax only). -/
public def BlockRows (_rows₀ : List Row) (_flagged : List Name) (_b : BlockDecl)
    (_rs : List Row) : Prop :=
  False

/-- The block's checks, as judgments over one predecessor. -/
public def BlockCheckEv (_P : Pred) (_b : BlockDecl) (_rs : List Row) : Type :=
  PEmpty

/-- Predecessor extension for an inductive block. -/
public noncomputable def extendBlock (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (_ev : BlockCheckEv P b rs) :
    Pred :=
  False.elim hrows

/-- Row list of `extendBlock`. -/
public theorem extendBlock_rows (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs) :
    (extendBlock P hrows ev).rows =
      P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) :=
  False.elim hrows

end Model
