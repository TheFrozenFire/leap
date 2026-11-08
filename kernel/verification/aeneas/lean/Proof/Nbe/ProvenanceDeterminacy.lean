import Proof.Nbe.ProvenanceSlot
import Proof.Nbe.SemanticComplete

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Determinacy of interpreted codes

`ValDenotes` is a relation, not a function: a closure whose terms read a
captured cell absent from its environment denotes once per assignment of that
cell, and a λ type realizes through a body chosen per fresh level. The
interpretations of links, conversions and joins equate every pair of meanings
of the codes they relate through their certificates, so each forces a
certificate's interpretation to be determinate (`Interp.Determinate`):
- `ProvInterpV.determinate`: a code linked to itself by `refl` under one
  valuation without designations;
- `ConvInterpV.determinate` and `JoinSoundV.determinate`: a code converted
  with itself by `convRefl`.
A fitting certificate's interpretation is determinate given determinate
neutral atoms (`CertFits.interp_determinate`): a Π certificate fixes its view's
witnesses (`ViewDen.equivalent`), and the atom certificate is the code's
denotation, determinate for capture-complete codes (`Determinate.of_cert`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- A code has at most one meaning through a certificate at a valuation. -/
def Interp.Determinate (W : World) (R : Reading V) (Δ : Ctx) (κ : ViewCert) (θ : Valuation V) (c : CVal) :
    Prop :=
  ∀ X Y, Interp W R Δ κ θ c X → Interp W R Δ κ θ c Y → X = Y

/-- **The provenance interpretation makes certified interpretations
determinate.** -/
theorem ProvInterpV.determinate {W : World} {R : Reading V} {Δ arg cert θ N}
    (hI : ProvInterpV W R Δ arg cert θ θ N) (hnone : ∀ k D, arg k D = none) {c κ w}
    (hc : cert c) (hf : CertFits W Δ κ c w) (hN : w + w < N) : Interp.Determinate W R Δ κ θ c := by
  have hb : Binds W R Δ arg θ θ :=
    ⟨rfl, rfl, fun _ _ _ => rfl, fun k D a h => by rw [hnone] at h; cases h⟩
  have hl : LinkV W Δ arg c c κ κ (0 + w + w) :=
    ⟨0, w, w, Prov.refl (fun k D a h => by rw [hnone] at h; cases h), hf, hf, rfl⟩
  intro X Y hX hY
  exact (hI hb).1 _ _ _ _ _ _ _ hc hc hl (by omega) hX hY

/-- **Conversion soundness makes certified interpretations determinate.** -/
theorem ConvInterpV.determinate {W : World} {R : Reading V} {Δ θ cert N}
    (hC : ConvInterpV W R Δ θ cert N) {c κ w} (hc : cert c) (hf : CertFits W Δ κ c w) (hN : 1 + w + w < N) :
    Interp.Determinate W R Δ κ θ c :=
  fun _ _ hX hY => hC _ _ _ _ _ _ _ hc hc ⟨_, _, _, DerivesS.convRefl, hf, hf, rfl⟩ hN hX hY

/-- **A join's soundness makes certified interpretations determinate.** -/
theorem JoinSoundV.determinate {W : World} {R : Reading V} {Δ θ arg cert N}
    (hs : JoinSoundV W R Δ θ arg cert N) {c κ w} (hc : cert c) (hf : CertFits W Δ κ c w) (hN : 1 + w + w < N) :
    Interp.Determinate W R Δ κ θ c :=
  fun _ _ hX hY => hs.conv _ _ _ _ _ _ _ hc hc ⟨_, _, _, DerivesS.convRefl, hf, hf, rfl⟩ hN hX hY

/-- **Certified codes are determinate** when certification carries capture
completeness, under a reading that is the world's, given determinate complete
λ types. -/
theorem Determinate.of_cert {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V} {cert : CVal → Prop}
    (hR : ReadingMatches W R)
    (hc : ∀ x, cert x → CVal.Complete W x)
    (hLT : ∀ d σ b, CVal.Complete W (.lamType d σ b) → Determinate W R Δ θ (.lamType d σ b)) {x}
    (hx : cert x) : Determinate W R Δ θ x :=
  (hc x hx).determinate hR hLT

/-- **A fitting certificate's interpretation is determinate**, given
determinate neutral atoms and a determinate denotation of the code when the
certificate is the atom one. -/
theorem CertFits.interp_determinate {W : World} {R : Reading V} {Δ θ κ c w}
    (hatom : ∀ θ h es, Determinate W R Δ θ (.neutral h es)) (hf : CertFits W Δ κ c w)
    (hden : κ = .atom → Determinate W R Δ θ c) : Interp.Determinate W R Δ κ θ c := by
  rintro X Y ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩
  rcases hf with hok | ⟨rfl, -, -⟩
  · exact (hT.equivalent hatom hok hT').meaning_eq
  · cases hT with
    | atom hX =>
      cases hT' with
      | atom hY => exact hden rfl _ _ hX hY

end Kernel.Proof.Nbe
