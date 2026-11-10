import Proof.Native.ModelConstruction
import Proof.Native.PackageReading

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v}

/-- Positional value agreement for the part of a fixed source that native
authorization retains at actual names. Fresh leaves require no such premise. -/
def KeptSupportAgreement (actual source : Env) (members : List Name)
    (before sourceVal : Name → (Name → Nat) → V) : Prop :=
  ∀ n ∈ members, ∀ a b, actual.find? n = some a → source.find? n = some b →
    ∀ us φ, us.length = b.toConstantVal.levelParams.length →
      sourceVal n (Level.substFn φ b.toConstantVal.levelParams us) =
        before n (Level.substFn φ a.toConstantVal.levelParams us)

/-- The exact structural projection handoff for placing a fixed source.
It concerns only availability of field positions, not their semantic values. -/
def PlacedSupportProjections (actual source extended : Env) (members : List Name) : Prop :=
  ∀ n i entry, source.findProj? n i = some entry →
    ∃ copied, extended.findProj? (Native.versionSupportPlacement actual members n) i = some copied

end Kernel.Proof.ModelConstruction
