module

public import Model.Pred
public import Model.Reserved
public import Model.Host

/-!
# Inductive block arm interface (milestone 1c)

Data type `BlockDecl`, exposed freshness and renaming helpers (`BlockFresh`, `BlockDecl.rename`),
and the encapsulated inductive-block boundary (`BlockRows`, `BlockCheckEv`, `extendBlock`,
`extendBlock_rows`, plus the exported `BlockRows` lemmas `fresh`, `reservedOK`,
`not_quotient`, `rename`, `primary_mem`, `not_axiom`, `flagged_rows`, `row_name_shape`). In milestone 1a, `BlockRows` and `BlockCheckEv` are unexposed and
uninhabited; milestone 1c replaces this file's bodies without changing `Model.Step`.
-/

namespace Model

open Metalean Metalean.Checker.Value

/-- A submitted inductive block (parameters count and type declarations). -/
public structure BlockDecl where
  params : Nat
  types : List IndDecl
  deriving DecidableEq, Repr

/-- Rename every constant reference in a `BlockDecl` by `ν`. -/
@[expose] public def BlockDecl.rename (ν : Renaming) (b : BlockDecl) : BlockDecl :=
  ⟨b.params, b.types.map (·.rename ν)⟩

/-- Freshness of the rows an inductive block installs against `rows₀` and `flagged`. -/
@[expose] public def BlockFresh (rows₀ : List Row) (flagged : List Name) (rs : List Row) : Prop :=
  (rs.map (·.name)).Nodup ∧
  ∀ r ∈ rs, r.name ≠ .anonymous ∧
    r.name ∉ rows₀.map (·.name) ∧
    r.name ∉ flagged ∧
    ¬ IsGeneratedRecName rows₀ r.name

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

/-- Every block layout installs fresh rows against `rows₀` and `flagged`. -/
public theorem BlockRows.fresh {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    BlockFresh rows₀ flagged rs :=
  False.elim h

/-- Every row installed by a block layout satisfies `ReservedOK rows₀`. -/
public theorem BlockRows.reservedOK {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ReservedOK rows₀ r :=
  False.elim h

/-- No row installed by a block layout has a quotient kind. -/
public theorem BlockRows.not_quotient {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName :=
  False.elim h

/-- Renaming a block layout across a dependency-closed cone preserves `BlockRows`. -/
public theorem BlockRows.rename {sp : List Name} {before before' : List Entry}
    {flagged flagged' : List Name} {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) flagged b rs)
    (_hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (_hrec : RecStable φ rs)
    (_hfresh : BlockFresh (logical before') flagged' (rs.map (·.rename φ))) :
    BlockRows (logical before') flagged' (b.rename φ) (rs.map (·.rename φ)) :=
  False.elim hrows

/-- Every block layout has nonempty `types` and installs rows for all submitted type-former and
constructor names. -/
public theorem BlockRows.primary_mem {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    b.types ≠ [] ∧
    ∀ t ∈ b.types, t.sig.name ∈ rs.map (·.name) ∧ ∀ c ∈ t.ctors, c.sig.name ∈ rs.map (·.name) :=
  False.elim h

/-- No row installed by a block layout has `.axiom` kind. -/
public theorem BlockRows.not_axiom {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, r.kind ≠ .axiom :=
  False.elim h

/-- If any submitted type or constructor in `b` is flagged unsafe, every row installed by the block
layout is flagged (`unsafeFlag = true ∨ partialFlag = true`). -/
public theorem BlockRows.flagged_rows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs)
    (_hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true :=
  False.elim h

/-- Every row installed by a block layout is named either after a submitted type former or
constructor, or as `T.rec` / `T₀.rec_k` (`1 ≤ k`). -/
public theorem BlockRows.row_name_shape {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name) ∨
      (∃ t ∈ b.types, r.name = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ r.name = .str t₀.sig.name s!"rec_{k}") :=
  False.elim h

/-- Every generated recursor name that `IsGeneratedRecName` reserves for a former of the block is
an installed recursor row of the same block. -/
public theorem BlockRows.recRows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ np ni ctors rec refl nst all res idx (n : Name),
      r.kind = .former np ni ctors rec refl nst all res idx →
      (n = .str r.name "rec" ∨
        (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}")) →
      ∃ r' ∈ rs, r'.name = n ∧ ∃ p i m mi rules kk T, r'.kind = .recursor p i m mi rules kk T :=
  False.elim h

end Model
