import Proof.Nbe.ProvenanceSlot

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Determinacy of interpreted codes

`ValDenotes` is a relation, not a function: a closure whose terms read a
captured cell absent from its environment denotes once per assignment of that
cell, even when graded. The interpretations of links, conversions and joins
equate every pair of denotations of the codes they relate, so each forces its
endpoints to be determinate (`Determinate`):
- `ProvInterp.determinate`: a certified code, linked to itself by `refl` under
  one valuation without designations;
- `ConvInterp.determinate` and `JoinSound.determinate`: a certified code,
  converted with itself by `convRefl`.
The obligations are therefore stated on certified codes, and certification
must exclude codes with several denotations at a valuation. The coherence
proofs equate two codes' denotations only through such an interpretation or
a single derivation, never because both denote. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A code has at most one denotation at a valuation. -/
def Determinate (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (c : CVal) : Prop :=
  ∀ X Y, ValDenotes W R Δ θ c X → ValDenotes W R Δ θ c Y → X = Y

/-- **The provenance interpretation makes certified codes determinate.** -/
theorem ProvInterp.determinate {W : World} {R : Reading V} {Δ arg cert θ N}
    (hI : ProvInterp W R Δ arg cert θ θ N) (hN : 0 < N) (hnone : ∀ k D, arg k D = none) {c}
    (hc : cert c) : Determinate W R Δ θ c := by
  have hb : Binds W R Δ arg θ θ :=
    ⟨rfl, rfl, fun _ _ _ => rfl, fun k D a h => by rw [hnone] at h; cases h⟩
  intro X Y hX hY
  exact (hI hb).1 _ _ _ _ _ hc hc (.refl fun k D a h => by rw [hnone] at h; cases h) hN hX hY

/-- **Conversion soundness makes certified codes determinate.** -/
theorem ConvInterp.determinate {W : World} {R : Reading V} {Δ θ cert N}
    (hC : ConvInterp W R Δ θ cert N) (hN : 1 < N) {c} (hc : cert c) : Determinate W R Δ θ c :=
  fun _ _ hX hY => hC _ _ _ _ _ hc hc .convRefl hN hX hY

/-- **A join's soundness makes certified codes determinate.** -/
theorem JoinSound.determinate {W : World} {R : Reading V} {Δ θ arg cert N}
    (hs : JoinSound W R Δ θ arg cert N) (hN : 1 < N) {c} (hc : cert c) : Determinate W R Δ θ c :=
  fun _ _ hX hY => hs.conv _ _ _ _ _ hc hc .convRefl hN hX hY

end Kernel.Proof.Nbe
