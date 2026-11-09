import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticView
import Proof.Nbe.SemanticCompleteRuns

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # The semantic theorems over certified interpretations

The statements of `SemanticSpec.lean` that relate denotations of arbitrary
codes are restated over certified interpretations (`Interp` through a
certificate fitting the code, `ViewCert.OK`): a raw denotation of a λ type is
one of the realizations its body admits, and its witnesses are not recorded.
For codes that are not λ types the atom certificate is the denotation, so
the restated statements give the raw ones there (`ConvSound.denotes`).

The statements relating a type code to its views are restated over the
selected views of directly witnessed certificates (`ViewCert.Direct`), where a
view is a realization (`ViewDen.realizes`). An instantiation certificate
records no typing of its argument, and its view, the instantiated code's
fibre, need not mean the instantiated type's denotation
(`EvalObstruction.inst_view_not_denotation`).

- `ConvSound`: con-leche's `DefEqSem` on certified endpoints;
- `Fundamental`: the fundamental theorem, given conversion soundness;
- `InferSoundFull`, `VTypeSound`, `InstSound`, `ReadyViewsGraded`: full
  inference, value typing, typed instantiation and the grading of views, over
  selected views. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Conversion**, con-leche's `DefEqSem`: two graded values with satisfied
leaves the kernel identifies mean equally through their certificates unless
one of them is the proof point. -/
def ConvSound (W : World) (R : Reading V) : Prop :=
  ∀ {history : Spec.DeclHistory} Δ θ a b κa κb wa wb x y, SemWorld history W R → FrameSat W R Δ θ → LeafSat W R Δ θ a → LeafSat W R Δ θ b →
    ValGraded W R Δ θ a → ValGraded W R Δ θ b → ViewCert.OK W Δ κa a wa → ViewCert.OK W Δ κb b wb →
    Interp W R Δ κa θ a x → Interp W R Δ κb θ b y → ConvD W Δ a b → x ≠ pt → y ≠ pt → x = y

/-- **Conversion of codes that are not λ types** relates their denotations. -/
theorem ConvSound.denotes {W : World} {R : Reading V} (h : ConvSound W R) {Δ θ a b x y}
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ) (hla : LeafSat W R Δ θ a) (hlb : LeafSat W R Δ θ b)
    (hga : ValGraded W R Δ θ a) (hgb : ValGraded W R Δ θ b) (ha : ¬ a.IsLamType) (hb : ¬ b.IsLamType)
    (hx : ValDenotes W R Δ θ a x) (hy : ValDenotes W R Δ θ b y) (hc : ConvD W Δ a b) (hxpt : x ≠ pt)
    (hypt : y ≠ pt) : x = y :=
  h Δ θ a b .atom .atom 0 0 x y hSW hFS hla hlb hga hgb (.atom ha) (.atom hb)
    (Interp.atom_iff.mpr hx) (Interp.atom_iff.mpr hy) hc hxpt hypt

/-- **The fundamental theorem**, proved by one structural induction: evaluation,
the typed fundamental lemma, realization existence and meaning, the readiness
of ready terms' denotations and of Π types' parts, and weak head reduction,
given conversion soundness. -/
def Fundamental (W : World) (R : Reading V) : Prop :=
  ConvSound W R → EvalSound W R ∧ ReadySound W R ∧ RealizesDenote W R ∧ ReadyRealizes W R ∧
    ReadyWellDenoted W R ∧ ReadyPiParts W ∧ WhnfSound W R

/-- **Full inference.** A fully checked term is well-denoted and belongs to the
selected view of its inferred type through every directly witnessed
certificate; that view is graded. -/
def InferSoundFull (W : World) (R : Reading V) : Prop :=
  ∀ {history : Spec.DeclHistory} Δ θ σ e τ ρ y κ w T, SemWorld history W R → FrameSat W R Δ θ → CapturesSat W R Δ θ .full σ e ρ →
    InferD W Δ .full σ e τ → TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
    ViewCert.OK W Δ κ τ w → κ.Direct τ → ViewDen W R Δ κ θ τ T →
    TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ T.Graded ∧ IOMem T y

/-- **Value typing**, at grade `g`: a complete value with satisfied leaves, in
a complete frame, belongs to the selected view of its derived, ready type
through every directly witnessed certificate (full) or, ready, satisfies it
hereditarily (infer-only). -/
def VTypeSound (W : World) (R : Reading V) (g : Grade) : Prop :=
  ∀ {history : Spec.DeclHistory} Δ θ a τ x κ w T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ → CVal.Complete W a →
    LeafSat W R Δ θ a → VTypeD W Δ g a τ → ValDenotes W R Δ θ a x → (g = .io → ∃ A, ReadyVal W Δ a A) →
    ReadyTypeSat W R Δ θ τ → ViewCert.OK W Δ κ τ w → κ.Direct τ → ViewDen W R Δ κ θ τ T →
    (g = .full → ValGraded W R Δ θ a ∧ IOMem T x) ∧ IORelN a.IsNeutral T x

/-- **Typed instantiation**: instantiating a Π-like code with typed captures,
complete in a complete frame, through a directly witnessed certificate's
selected view, by a checked, domain-compatible, complete argument in the
view's domain, yields a type whose selected view through every directly
witnessed certificate means the view's fibre at the argument. The views
themselves may differ: a variable fibre is an atom while the instantiated
type may be a Π (`SemanticCases.inst_views_differ`). -/
def InstSound (W : World) (R : Reading V) : Prop :=
  ∀ {history : Spec.DeclHistory} Δ θ p a τ κp wp code D B x κ w T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ →
    CVal.Complete W p → ValComplete W a → LeafSat W R Δ θ p → LeafSat W R Δ θ a →
    ViewCert.OK W Δ κp p wp → κp.Direct p → ViewDen W R Δ κp θ p (.pi code D B) → ValDenotes W R Δ θ a x →
    x ∈ˢ D → PiCapturesSat W R Δ θ p → InstCompatible W Δ p a → InstD W Δ p a τ →
    ViewCert.OK W Δ κ τ w → κ.Direct τ → ViewDen W R Δ κ θ τ T → T.meaning = (B x).meaning

/-- **The selected views of a ready type are graded**, through directly
witnessed certificates, for a complete type in a complete frame. -/
def ReadyViewsGraded (W : World) (R : Reading V) : Prop :=
  ∀ {history : Spec.DeclHistory} Δ θ τ κ w T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ → CVal.Complete W τ →
    LeafSat W R Δ θ τ → ReadyTypeSat W R Δ θ τ → ViewCert.OK W Δ κ τ w → κ.Direct τ →
    ViewDen W R Δ κ θ τ T → T.Graded

end Kernel.Proof.Nbe
