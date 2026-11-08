import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticView

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The semantic theorems over certified interpretations

The statements of `SemanticSpec.lean` that relate denotations of arbitrary
codes are restated over certified interpretations (`Interp` through a
certificate fitting the code, `CertFits`): a raw denotation of a λ type is
one of the realizations its body admits, and its witnesses are not recorded.
For codes that are not λ types the atom certificate is the denotation, so
the restated statements give the raw ones there (`ConvSound.denotes`).

- `ConvSound`: con-leche's `DefEqSem` on certified endpoints;
- `Fundamental`: the fundamental theorem, given conversion soundness. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Conversion**, con-leche's `DefEqSem`: two graded values with satisfied
leaves the kernel identifies mean equally through their certificates unless
one of them is the proof point. -/
def ConvSound (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ a b κa κb wa wb x y, SemWorld W R → FrameSat W R Δ θ → LeafSat W R Δ θ a → LeafSat W R Δ θ b →
    ValGraded W R Δ θ a → ValGraded W R Δ θ b → CertFits W Δ κa a wa → CertFits W Δ κb b wb →
    Interp W R Δ κa θ a x → Interp W R Δ κb θ b y → ConvD W Δ a b → x ≠ pt → y ≠ pt → x = y

/-- **Conversion of codes that are not λ types** relates their denotations. -/
theorem ConvSound.denotes {W : World} {R : Reading V} (h : ConvSound W R) {Δ θ a b x y}
    (hSW : SemWorld W R) (hFS : FrameSat W R Δ θ) (hla : LeafSat W R Δ θ a) (hlb : LeafSat W R Δ θ b)
    (hga : ValGraded W R Δ θ a) (hgb : ValGraded W R Δ θ b) (ha : ¬ a.IsLamType) (hb : ¬ b.IsLamType)
    (hx : ValDenotes W R Δ θ a x) (hy : ValDenotes W R Δ θ b y) (hc : ConvD W Δ a b) (hxpt : x ≠ pt)
    (hypt : y ≠ pt) : x = y :=
  h Δ θ a b .atom .atom 0 0 x y hSW hFS hla hlb hga hgb (Or.inr ⟨rfl, ha, rfl⟩) (Or.inr ⟨rfl, hb, rfl⟩)
    (Interp.atom_iff.mpr hx) (Interp.atom_iff.mpr hy) hc hxpt hypt

/-- **The fundamental theorem**, proved by one structural induction: evaluation,
the typed fundamental lemma, realization existence and meaning, the readiness
of ready terms' denotations and of Π types' parts, and weak head reduction,
given conversion soundness. -/
def Fundamental (W : World) (R : Reading V) : Prop :=
  ConvSound W R → EvalSound W R ∧ ReadySound W R ∧ RealizesDenote W R ∧ ReadyRealizes W R ∧
    ReadyWellDenoted W R ∧ ReadyPiParts W ∧ WhnfSound W R

end Kernel.Proof.Nbe
