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
its constants are clean in the declaration history (`TracedClean`).

**Uniqueness of value types** (`TypeJoinT`) is a hypothesis family too: two
recorded value-type derivations of one code at one valuation, with recorded
certificates, mean equally. Its step is an induction on the two derivations:
- tag variants invert (`vtypeVariant`); sorts, literals, Π codes and λ-type
  codes are typed syntax-directedly;
- a neutral's head types are exact for rigid and local heads and two
  evaluations of the declared type for constants; along the spine, weak-head
  reduction keeps meanings and a Π code's instantiation at the one argument
  is its codomain's evaluation. Spine types are evaluation results, never λ
  types, so the application case calls no kind of this order: it is
  structural in the two spine derivations and uses evaluation and weak-head
  soundness at one valuation, from the semantic package. Full spines' argument
  checks are not consumed;
- a closure's types `lamType D₁ σ b` and `lamType D₂ σ b` have domains
  evaluated from one occurrence under one environment (the interpretation of
  a same-occurrence link of reflexive cells) and fibres that are two
  infer-only inferences of `b` under `σ` extended by the certificates' fresh
  rigid variables bound to one value (type coherence across the binder link).
These calls record the typing derivations' dependencies and the
certificates' nodes, without the typing nodes themselves. The certificates
do not reach those nodes (`TypeJoinT`'s independence premise; fresh recording
gives it), so every call is strictly below (`typeJoin_decreases`): the step
uses no kind at equal support. The evaluation and weak-head soundness it
uses consume no type join: `Fundamental` states them given conversion
soundness alone, over readiness (`ReadyTerm`, `ReadyVal`), which changes a
value's type only along a recorded conversion (`ReadyVal.conv`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- The kinds' ranks beyond the cycle's: the hypothesis families rank with
runs, below a link's interpretation. -/
def rankConv : Nat := 0
def rankInfer : Nat := 0
def rankInst : Nat := 0
def rankCert : Nat := 0
def rankJoin : Nat := 0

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

/-- **Uniqueness of value types at instance `o`** (hypothesis family): two
recorded value-type derivations of one code, with recorded certificates that
do not reach the typing nodes, give types meaning equally at one valuation. -/
def TypeJoinT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V)
    (cert : CVal → Prop) (o : SupInst) : Prop :=
  ∀ c g₁ g₂ t₁ t₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, cert t₁ → cert t₂ → DerivesT W tr Δ (.vtype g₁ c t₁) n₁ →
    DerivesT W tr Δ (.vtype g₂ c t₂) n₂ → ViewCertT.OK W tr Δ κ₁ t₁ S₁ → ViewCertT.OK W tr Δ κ₂ t₂ S₂ →
    n₁ ∉ tr.supp (S₁ ∪ S₂) → n₂ ∉ tr.supp (S₁ ∪ S₂) → o = ⟨rankJoin, insert n₁ (insert n₂ (S₁ ∪ S₂))⟩ →
    Interp W R Δ κ₁ θ t₁ X → Interp W R Δ κ₂ θ t₂ Y → X = Y

/-- **`TypeJoinT`'s step decreases**: a call recording the certificates' nodes
and the typing derivations' dependencies, not the typing nodes, is strictly
below, whatever its kind. -/
theorem typeJoin_decreases {T : Trace} {n₁ n₂ r : Nat} {S C : Finset Nat}
    (hC : ∀ i ∈ C, (∃ j ∈ S, T.Reach j i) ∨ (∃ j ∈ T.deps n₁, T.Reach j i) ∨ ∃ j ∈ T.deps n₂, T.Reach j i)
    (h₁ : n₁ ∉ T.supp S) (h₂ : n₂ ∉ T.supp S) :
    (supportOrder T).rel ⟨r, C⟩ ⟨rankJoin, insert n₁ (insert n₂ S)⟩ := by
  have hm : max n₁ n₂ = n₁ ∨ max n₁ n₂ = n₂ := by omega
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := max n₁ n₂) (fun i hi => ?_) ?_ ?_)
  · rcases hC i hi with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · exact ⟨j, by simp [hj], h⟩
    · exact ⟨n₁, by simp, .dep hj h⟩
    · exact ⟨n₂, by simp, .dep hj h⟩
  · exact Trace.mem_supp.mpr ⟨max n₁ n₂, by rcases hm with h | h <;> simp [h], .refl⟩
  · intro h
    obtain ⟨i, hi, hit⟩ := Trace.mem_supp.mp h
    rcases hC i hi with ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩
    · have hr : max n₁ n₂ ∈ T.supp S := Trace.mem_supp.mpr ⟨j, hj, hji.trans hit⟩
      rcases hm with hm | hm <;> rw [hm] at hr
      · exact h₁ hr
      · exact h₂ hr
    · have := (hji.trans hit).le; have := T.deps_lt _ _ hj; omega
    · have := (hji.trans hit).le; have := T.deps_lt _ _ hj; omega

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
  typeJoin : TypeJoinT W R Δ tr θ cert o
  typeJoinSource : TypeJoinT W R Δ tr θs cert o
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
