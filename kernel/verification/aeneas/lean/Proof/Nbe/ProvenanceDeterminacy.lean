import Proof.Nbe.ProvenanceSlot
import Proof.Nbe.SemanticComplete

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
carries capture completeness (`CVal.Complete`), which supplied derivations
preserve from well-scoped inputs (`DerivesS.complete`): certified codes are
then determinate given determinate complete λ types (`Determinate.of_cert`).
The coherence proofs equate two codes' denotations only through such an
interpretation or a single derivation, never because both denote. -/

universe v

variable {V : Type v} [SetTheory V]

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

/-- **Certified codes are determinate** when certification carries capture
completeness, under a reading that is the world's, given determinate complete
λ types. -/
theorem Determinate.of_cert {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V} {cert : CVal → Prop}
    (hR : ReadingMatches W R)
    (hc : ∀ x, cert x → CVal.Complete W x)
    (hLT : ∀ d σ b, CVal.Complete W (.lamType d σ b) → Determinate W R Δ θ (.lamType d σ b)) {x}
    (hx : cert x) : Determinate W R Δ θ x :=
  (hc x hx).determinate hR hLT

end Kernel.Proof.Nbe
