module

public import LeapRefinement.Statement.Reads

/-!
# End-statement `Realizes` (milestone 5.0, `kernel-end-statement-leap.md` §1.8)

`Decl.sigs`, `Decl.safe`, `Decl.addsEntry`, `Decl.value?`, `Decl.isTheorem`, `ownLevels`,
`Declared`, `quotRole`, `BlockOK`, `KindOK`, and `Realizes`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Signature Decl IndDecl CtorDecl QuotKind)

/-- Signatures (name, universe parameters, and type) of all primary declarations introduced by `d`. -/
def Decl.sigs : Decl → List Signature
  | .axiom s _ | .definition s _ _ _ | .theorem s _ | .opaque s _ _ | .quotient s _ => [s]
  | .inductive _ types => types.flatMap fun t => t.sig :: t.ctors.map (·.sig)
  | .mutualDefs defs _ => defs.map (·.sig)

/-- Returns `true` when declaration `d` carries neither an `unsafe` nor a `partial` flag. -/
def Decl.safe : Decl → Bool
  | .axiom _ u | .opaque _ _ u => !u
  | .definition _ _ _ s => s == .safe
  | .theorem .. | .quotient .. => true
  | .inductive _ types => types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)
  | .mutualDefs .. => false

/-- Returns `true` when safe declaration `d` appends a new entry to the Metalean environment (all safe declarations except `Quot.mk`, `Quot.lift`, and `Quot.ind`, which belong to `Quot`'s entry). -/
def Decl.addsEntry : Decl → Bool
  | .quotient _ .type => true
  | .quotient _ _ => false
  | d => Decl.safe d

/-- Body term submitted for `d` paired with whether the constant unfolds definitionally to that body (`true` for definitions, `false` for theorems and opaques). -/
def Decl.value? : Decl → Option (Term × Bool)
  | .definition _ v _ _ => some (v, true)
  | .theorem _ v | .opaque _ v _ => some (v, false)
  | _ => none

/-- Returns `true` when `d` is a theorem declaration (whose type must inhabit `Prop`). -/
def Decl.isTheorem : Decl → Bool
  | .theorem .. => true
  | _ => false

/-- Identity list of universe parameter variables `[0, ..., ℓ - 1]` for a declaration with `ℓ` universe parameters. -/
def ownLevels (ℓ : Nat) : List (Level ℓ) :=
  (List.finRange ℓ).map .param

/-- Signature `s` is realized in `(E, ρ)` at its submitted type, with any submitted body well typed (and definitionally equal if unfolding) and theorems living in `Prop`. -/
def Declared {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (s : Signature) (val : Option (Term × Bool))
    (isThm : Bool) : Prop :=
  ∃ (_ : s.params.Nodup) (A h : Expr ζ s.params.length 0) (u : Level s.params.length),
    TypedReads E ρ s.params .nil s.type A (.sort u) ∧ (isThm = true → u = .zero) ∧
    ρ.head s.name (ownLevels s.params.length) = some h ∧ (E[.nil] ⊢ h : A) ∧
    ∀ v unfolds, val = some (v, unfolds) →
      ∃ w, TypedReads E ρ s.params .nil v w A ∧ (unfolds = true → (E[.nil] ⊢ h ≡ w : A))

/-- Maps a quotient member kind (`type`, `ctor`, `lift`, `ind`) to its role coordinate in quotient entry `η`. -/
def quotRole {ζ : Sigs} (η : Head ζ .quot) : QuotKind → RoleCoord (ζ := ζ)
  | .type => .quotTy η
  | .ctor => .quotMk η
  | .lift => .quotLift η
  | .ind => .quotInd η

/-- An inductive declaration matches a single inductive block entry of `E` in parameter count, type order, index counts, constructor order and field counts, and generated recursor names. -/
def BlockOK {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (np : Nat) (types : List IndDecl) : Prop :=
  ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (hs : types.length = ι.nsorts),
    ι.nparams = np ∧
    (∃ d, ρ.indDecor η = some d) ∧
    (∀ i : Fin types.length,
      let t := types[i]
      let s : Fin ι.nsorts := i.cast hs
      ρ.coord t.sig.name = some (.ind η s) ∧
      ι.nindices s = t.indices ∧
      ρ.coord (.str t.sig.name "rec") = some (.recr η (.inl s)) ∧
      ∃ hc : t.ctors.length = ι.nctors s,
        ∀ j : Fin t.ctors.length,
          ρ.coord t.ctors[j].sig.name = some (.ctor η s (j.cast hc)) ∧
          ι.allCtorArity (.inl s) (j.cast hc) = t.ctors[j].fields) ∧
    (∀ t₀, types.head? = some t₀ → ∀ a : Fin ι.nnested,
      ρ.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr η (.inr a)))

/-- Each safe declaration kind maps to the matching Metalean entry kind (both theorems and opaques are opaque constants in the calculus). -/
def KindOK {ζ : Sigs} (E : Env ζ) (ρ : Roles E) : Decl → Prop
  | .axiom s _ => ∃ η, ρ.coord s.name = some (.const .axiom s.params.length η)
  | .definition s _ _ _ => ∃ η, ρ.coord s.name = some (.const .def s.params.length η)
  | .theorem s _ | .opaque s _ _ => ∃ η, ρ.coord s.name = some (.const .opaque s.params.length η)
  | .quotient s k => ∃ η, ρ.coord s.name = some (quotRole η k)
  | .inductive np types => BlockOK E ρ np types
  | .mutualDefs .. => True

/-- Metalean environment `(E, ρ)` faithfully implements exactly the safe declarations of `ds` in order, with matching kinds, axioms, and no unsafe or partial declarations included. -/
structure Realizes {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl) : Prop where
  declared : ∀ d ∈ ds, Decl.safe d = true → ∀ s ∈ Decl.sigs d, Declared E ρ s (Decl.value? d) (Decl.isTheorem d)
  kinds : ∀ d ∈ ds, Decl.safe d = true → KindOK E ρ d
  count : ζ.length = 1 + (ds.filter Decl.addsEntry).length
  position : ∀ (i : Nat) (h : i < (ds.filter Decl.addsEntry).length),
    ∀ s ∈ Decl.sigs ((ds.filter Decl.addsEntry)[i]'h),
      ∀ rc, ρ.coord s.name = some rc → rc.entryIndex = i + 1
  named : ∀ n rc, ρ.coord n = some rc →
    (∃ d ∈ ds, Decl.safe d = true ∧ n ∈ (Decl.sigs d).map (·.name)) ∨
    (∃ ι, ∃ (η : Head ζ (.inductive ι)) (s : ι.SortIdx), rc = .recr η s)
  axioms : ∀ {nl} (η : Head ζ (.const .axiom nl)),
    ∃ s, Decl.axiom s false ∈ ds ∧ ρ.coord s.name = some (.const .axiom nl η)
  outside : ∀ d ∈ ds, Decl.safe d = false → ∀ s ∈ Decl.sigs d, ρ.coord s.name = none

end Leap.Statement
