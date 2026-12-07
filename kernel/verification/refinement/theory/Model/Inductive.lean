module

public import Model.Pred

/-!
# Inductive block arm interface (milestone 1c)

Data types (`BlockDecl`, `Registry`), `BlockLayout`, `BlockEv`, `block_wf`, and `block_supported`.
In milestone 1a, `BlockLayout` and `BlockEv` are unexposed and uninhabited; milestone 1c replaces
this file's bodies without changing any other file of `Model`.
-/

namespace Model

open Metalean Metalean.Checker.Value

/-- A submitted inductive block (parameters count and type declarations). -/
public structure BlockDecl where
  params : Nat
  types : List IndDecl
  deriving DecidableEq, Repr

/-- Registry of nested inductive occurrences discovered for a block. -/
public structure Registry where
  entries : List (Name × List ULevel × List Term)
  deriving DecidableEq, Repr

/-- The layout of an accepted block: which rows it installs (syntax only). -/
public def BlockLayout (_rows₀ : List Row) (_flagged : List Name) (_b : BlockDecl)
    (_reg : Registry) (_rs : List Row) : Prop :=
  False

/-- The block's checks, as judgments over one predecessor. -/
public def BlockEv (_P : Pred) (_b : BlockDecl) (_reg : Registry) : Type :=
  PEmpty

/-- Well-formedness and model-supported extension for an inductive block. -/
public theorem block_wf (P : Pred) {flagged : List Name} {b : BlockDecl} {reg : Registry}
    {rs : List Row} (hlay : BlockLayout P.rows flagged b reg rs) (_ev : BlockEv P b reg) :
    ∃ P' : Pred, P'.rows = P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) :=
  False.elim hlay

/-- Model support for an inductive block. -/
public theorem block_supported (P : Pred) {flagged : List Name} {b : BlockDecl} {reg : Registry}
    {rs : List Row} (hlay : BlockLayout P.rows flagged b reg rs) (_ev : BlockEv P b reg) :
    True :=
  False.elim hlay

end Model
