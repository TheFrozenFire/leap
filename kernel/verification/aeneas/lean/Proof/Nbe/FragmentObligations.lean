import Proof.Nbe.ProvenanceTraced
import Proof.Spec.CleanDerivation

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The closed fragment's obligations over the support order

The fragment's obligations are stated over traced derivations, each at an
**instance** `⟨rank, roots⟩` of the support order (`supportOrder`): its
kind's rank and the trace nodes its evidence and runs record. The fragment's
own kinds are the interpretation of its links over denotations (`ProvInterpT`), the
coherence of closure bodies (`BodyCoherenceT`), the soundness of β runs
(`RunSoundT`) and the certificates of evaluated closures (`EvalCertT`).
Conversion soundness (`ConvInterpT`) and the denotations of inferred and
instantiated types (`InferDenotesT`, `InstDenotesT`) are the hypothesis
families: stated at instances of the same order, so that a step of the same
well-founded induction supplies them from the obligations strictly below
(`FragAll`, `fragment_of_steps`). Every recorded derivation is supported:
its constants are clean in the declaration history (`TracedClean`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- The kinds' ranks beyond the cycle's: the hypothesis families rank with
runs, below a link's interpretation. -/
def rankConv : Nat := 0
def rankInfer : Nat := 0
def rankInst : Nat := 0
def rankCert : Nat := 0

/-- **Every recorded derivation is supported**: its constants are clean. -/
def TracedClean (history : Spec.DeclHistory) (W : World) (R : Reading V) (tr : Trace) : Prop :=
  ∀ Δ J n, DerivesT W tr Δ J n → ModelConstruction.CleanDerives history W R Δ J

/-- **The interpretation of a recorded link at instance `o`**: under
valuations binding the designations, its endpoints denote equally, the
source endpoint at the source valuation. The fragment's links connect
environment cells, evaluation results, designated rigid variables and their
arguments: complete codes that are not λ types, which mean their
denotations. Two certificates of one λ type select independently recorded
witnesses, so a link between λ types has no certificate-independent
meaning; λ types are compared only through the certificates a run records
(`BodyCoherenceT`). -/
def ProvInterpT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg θs θ → ∀ x y S X Y, ValComplete W x → ValComplete W y → ProvT W tr Δ arg x y S →
    o = ⟨rankInterp, S⟩ → ValDenotes W R Δ θs x X → ValDenotes W R Δ θ y Y → X = Y

/-- **Conversion soundness at instance `o`** (hypothesis family): a recorded
conversion between certified codes relates their meanings. -/
def ConvInterpT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V)
    (cert : CVal → Prop) (o : SupInst) : Prop :=
  ∀ x y κx κy n Sx Sy X Y, cert x → cert y → ConvEitherT W tr Δ x y n →
    ViewCertT.OK W tr Δ κx x Sx → ViewCertT.OK W tr Δ κy y Sy → o = ⟨rankConv, insert n (Sx ∪ Sy)⟩ →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y

/-- **A recorded full inference's type means something** at instance `o`
(hypothesis family), under captures that denote. -/
def InferDenotesT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ σ e τ n κ Sκ, (∀ i c, σ.cell i = some c → ∃ X, ValDenotes W R Δ θ c X) →
    DerivesT W tr Δ (.infer .full σ e τ) n → ViewCertT.OK W tr Δ κ τ Sκ → o = ⟨rankInfer, insert n Sκ⟩ →
    ∃ X, Interp W R Δ κ θ τ X

/-- **A recorded instantiation's type means something** at instance `o`
(hypothesis family), for a Π-like code and an argument that mean something. -/
def InstDenotesT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ P x τ n κP SP κ Sκ, DerivesT W tr Δ (.inst P x τ) n → ViewCertT.OK W tr Δ κP P SP →
    ViewCertT.OK W tr Δ κ τ Sκ → o = ⟨rankInst, insert n (SP ∪ Sκ)⟩ →
    (∃ X, Interp W R Δ κP θ P X) → (∃ X, ValDenotes W R Δ θ x X) → ∃ Y, Interp W R Δ κ θ τ Y

/-- **Typing coherence of a closure body at instance `o`**: a recorded
generic full inference of the body under captures denoting at the source
valuation, its recorded actual evaluation under linked captures denoting at
the actual valuation, and a recorded infer-only value type of the result give
equal meanings through certificates of the two types. -/
def BodyCoherenceT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg θs θ →
  ∀ σg σa b bt r τ S ng ne nv κbt κτ Sbt Sτ X Y,
    (∀ i c, σg.cell i = some c → ∃ X, ValDenotes W R Δ θs c X) →
    (∀ i c, σa.cell i = some c → ∃ X, ValDenotes W R Δ θ c X) →
    CellsLinkedT W tr Δ arg (Mentions W b) σg σa S →
    DerivesT W tr Δ (.infer .full σg b bt) ng → DerivesT W tr Δ (.eval σa b r) ne →
    DerivesT W tr Δ (.vtype .io r τ) nv → ViewCertT.OK W tr Δ κbt bt Sbt → ViewCertT.OK W tr Δ κτ τ Sτ →
    o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩ →
    Interp W R Δ κbt θs bt X → Interp W R Δ κτ θ τ Y → X = Y

/-- **The fragment's obligations and hypothesis families at one instance.** -/
structure FragAll (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (cert : CVal → Prop) (θs θ : Valuation V) (o : SupInst) : Prop where
  interp : ProvInterpT W R Δ tr arg θs θ o
  body : BodyCoherenceT W R Δ tr arg θs θ o
  conv : ConvInterpT W R Δ tr θ cert o
  convSource : ConvInterpT W R Δ tr θs cert o
  infer : InferDenotesT W R Δ tr θs o
  inst : InstDenotesT W R Δ tr θs o

/-- **The fragment closes under the support order**, given each kind's step:
its claim at an instance from every kind's claim strictly below it. The
hypothesis families enter only through their steps, in the form a later case
of the same induction supplies. -/
theorem fragment_of_steps {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {cert : CVal → Prop} {θs θ : Valuation V}
    (step : ∀ o, (∀ o', (supportOrder tr).rel o' o → FragAll W R Δ tr arg cert θs θ o') →
      FragAll W R Δ tr arg cert θs θ o) :
    ∀ o, FragAll W R Δ tr arg cert θs θ o :=
  fun o => (supportOrder tr).wf.induction o step

end Kernel.Proof.Nbe
