module

public import SessionTheory.World

/-! # Quotient groups at an introducing capture -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

structure QuotCapture where
  row : Placement
  kind : KQuotKind
  eqFormer : Placement
  eqCtor : Placement
  family : Option Placement
  mkRow : Option Placement

def quotRole {ζ : Sigs} (k : KQuotKind) (h : Head ζ .quot) : RoleCoord (ζ := ζ) :=
  match k with
  | .type => .quotTy h
  | .mk => .quotMk h
  | .lift => .quotLift h
  | .ind => .quotInd h

theorem quotRole_inj {ζ : Sigs} (k : KQuotKind) {h h' : Head ζ .quot}
    (eq : quotRole k h = quotRole k h') : h = h' := by
  cases k <;> cases eq <;> rfl

def eqRole (c : QuotCapture) (W : TWorld) (η : Head W.ζ (.inductive Eq.sig)) : Prop :=
  W.coord c.eqFormer = some (.ind η ⟨0, by decide⟩) ∧
  W.coord c.eqCtor = some (.ctor η ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
  (W.E.get η).block = Eq.block

def QuotGroups (captures : List QuotCapture) (W : TWorld) : Prop :=
  ∀ c ∈ captures, ∃ ηQ ηEq,
    eqRole c W ηEq ∧ (W.E.get ηQ).eqHead = ηEq ∧
    W.coord c.row = some (quotRole c.kind ηQ) ∧
    (match c.kind with
     | .type => c.family = none ∧ c.mkRow = none
     | .mk => (∃ o, c.family = some o ∧ W.coord o = some (.quotTy ηQ)) ∧ c.mkRow = none
     | .lift | .ind =>
       (∃ o, c.family = some o ∧ W.coord o = some (.quotTy ηQ)) ∧
       (∃ o, c.mkRow = some o ∧ W.coord o = some (.quotMk ηQ)))

def QuotUnique (captures : List QuotCapture) : Prop :=
  ∀ c ∈ captures, ∀ d ∈ captures, ∀ o,
    c.kind = d.kind → c.family = some o → d.family = some o → c.row = d.row

def quotKind (captures : List QuotCapture) (W : TWorld) : Prop :=
  ∀ p k ηQ, W.coord p = some (quotRole k ηQ) → ∃ c ∈ captures, c.row = p ∧ c.kind = k

/-- A new member of a unique quotient family has a vacant coordinate in the predecessor. -/
theorem vacant_of_unique {W : TWorld} {prior next : List QuotCapture}
    (kept : prior ⊆ next) (unique : QuotUnique next) (groups : QuotGroups prior W)
    (kinds : quotKind prior W) {q : QuotCapture} (installed : q ∈ next)
    (fresh : ∀ c ∈ prior, c.row ≠ q.row) (member : q.kind ≠ .type)
    {o : Placement} {η : Head W.ζ .quot} (family : q.family = some o)
    (typeCoord : W.coord o = some (.quotTy η)) :
    ∀ p, W.coord p ≠ some (quotRole q.kind η) := by
  intro p h
  obtain ⟨c, hc, hp, hk⟩ := kinds p q.kind η h
  obtain ⟨η', _, _, _, hcCoord, hcGroup⟩ := groups c hc
  have hCoord : W.coord c.row = some (quotRole c.kind η) := by rw [hp, hk, h]
  have hη : η' = η := quotRole_inj c.kind (Option.some.inj (hcCoord.symm.trans hCoord))
  subst η'
  have hcFamily : ∃ o', c.family = some o' ∧ W.coord o' = some (.quotTy η) := by
    cases hKind : c.kind with
    | type => exact (member (hk.symm.trans hKind)).elim
    | mk | lift | ind => exact (by rw [hKind] at hcGroup; exact hcGroup.1)
  obtain ⟨o', hFamily, hType⟩ := hcFamily
  have hOwner : o' = o := W.coordInj _ _ _ hType typeCoord
  subst o'
  exact fresh c hc (unique c (kept hc) q installed o hk hFamily family)

end Leap.ModuleTheory
