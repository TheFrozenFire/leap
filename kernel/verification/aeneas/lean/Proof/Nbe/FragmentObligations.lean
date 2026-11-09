import Proof.Nbe.FragmentRename
import Proof.Spec.CleanDerivation

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The closed fragment's obligations over the support order

The fragment's obligations are stated over traced derivations, each at an
**instance** `⟨rank, roots⟩` of the support order (`supportOrder`): its
kind's rank and the trace nodes its evidence and runs record. The fragment's
own kinds are the interpretation of its links over denotations (`ProvInterpT`), the
coherence of value types across a link (`TypeCohT`), the coherence of
inferred types across linked environments (`InferCohT`) and the coherence of
closure bodies (`BodyCoherenceT`).
Conversion soundness (`ConvInterpT`) and the denotations of inferred and
instantiated types (`InferDenotesT`, `InstDenotesT`) are the hypothesis
families: stated at instances of the same order, so that a step of the same
well-founded induction supplies them from the obligations strictly below
(`FragAll`, `fragment_of_steps`). Every recorded derivation is supported:
its constants are clean in the declaration history (`TracedClean`). Typing
derivations and observations are recorded independently of the evidence they
are compared through: their supports are disjoint from it, as fresh recording
gives.

**Type coherence and body coherence.** A body coherence compares types of
linked values (its variable case, `TypeCohT`) strictly below: the generic
inference node is dropped and nothing else reaches it. A type coherence whose
rigid argument was checked by inferring the occurrence it came from compares
that inference with the argument's value type, a body coherence on that
occurrence at the link's own nodes: equal support, and the rank decreases
(`typeCoh_body_le`).

**Steps at equal support.** Three steps keep the support and decrease only
the rank:
- interpretation → run soundness (`linkRun_le`);
- type coherence → body coherence at the link's nodes (`typeCoh_body_le`);
- type coherence → uniqueness of value types (`typeCoh_join_le`): a rigid
  argument's recorded checked type against the target's typing, whose node
  the type coherence records. Uniqueness of value types has a lower rank, so
  its step may call type coherence only strictly below in support, as its
  calls drop both typing nodes (`typeJoin_decreases`).

A type coherence's calls of conversion soundness, on its certificates'
binder conversions and its links' recorded conversions, drop both typing
nodes, which nothing else reaches: they are strictly below. Conversion
soundness has the lowest rank, so a step proving it may call type
coherence, inference coherence, body coherence and link interpretation only
strictly below in support: at equal support none of them is below it, and
with the rank-only steps such calls would form a cycle.

**Uniqueness of value types** (`TypeJoinT`) is a hypothesis family too: two
recorded value-type derivations of one code up to tag variants at one
valuation, with recorded certificates, mean equally. Its step is an induction on the two derivations:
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
do not reach those nodes (`TypeJoinT`'s independence premise), so every call is strictly below (`typeJoin_decreases`): the step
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
def rankTypeCoh : Nat := 1
def rankInferCoh : Nat := 1

/-- **Every recorded derivation is supported**: its constants are clean. -/
def TracedClean (history : Spec.DeclHistory) (W : World) (R : Reading V) (tr : Trace) : Prop :=
  ∀ Δ J n, DerivesT W tr Δ J n → ModelConstruction.CleanDerives history W R Δ J

/-- **The binder designations' types mean alike**: a rigid variable designated
as a binder and the other side's binder have types meaning one set, whenever
both mean something. A fibre comparison designating two certificates'
binders establishes it from their recorded binder conversions and the
domains' common meaning. -/
def BinderTypes (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (bnd : Nat → CVal → Prop) (θs θ : Valuation V) : Prop :=
  ∀ k A k' A', bnd k A → arg k A = some (.rigidVar k' A') → ∀ X Y, ValDenotes W R Δ θs A X →
    ValDenotes W R Δ θ A' Y → X = Y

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
    (bnd : Nat → CVal → Prop) (M : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → ∀ x y S X Y, ValComplete W x → ValComplete W y → ProvT W tr Δ arg bnd M x y S →
    o = ⟨rankInterp, S⟩ → ValDenotes W R Δ θs x X → ValDenotes W R Δ θ y Y → X = Y

/-- **Conversion soundness at instance `o`** (hypothesis family): a recorded
conversion between certified codes relates their meanings. -/
def ConvInterpT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V)
    (cert : CVal → Prop) (o : SupInst) : Prop :=
  ∀ x y κx κy n Sx Sy X Y, cert x → cert y → ConvEitherT W tr Δ x y n →
    ViewCertT.OK W tr Δ κx x Sx → ViewCertT.OK W tr Δ κy y Sy → o = ⟨rankConv, insert n (Sx ∪ Sy)⟩ →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y

/-- **Uniqueness of value types at instance `o`** (hypothesis family): two
recorded value-type derivations of one code up to tag variants, in any
universe-parameter scopes, with certificates recorded independently of the
typing derivations, give types meaning equally at one valuation. -/
def TypeJoinT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V)
    (cert : CVal → Prop) (o : SupInst) : Prop :=
  ∀ c c' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, cert t₁ → cert t₂ →
    (c' = c ∨ TagVariant W.ClassFits c c') → DerivesT W tr (Δ.rescope ps₁ sc₁) (.vtype g₁ c t₁) n₁ →
    DerivesT W tr (Δ.rescope ps₂ sc₂) (.vtype g₂ c' t₂) n₂ → ViewCertT.OK W tr Δ κ₁ t₁ S₁ →
    ViewCertT.OK W tr Δ κ₂ t₂ S₂ →
    Disjoint (tr.supp {n₁}) (tr.supp (S₁ ∪ S₂)) → Disjoint (tr.supp {n₂}) (tr.supp (S₁ ∪ S₂)) →
    o = ⟨rankJoin, insert n₁ (insert n₂ (S₁ ∪ S₂))⟩ →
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

/-- **Type coherence across a link at instance `o`**: under valuations binding
the designations, recorded value types of a link's endpoints, with recorded
certificates independent of the typings, mean equally, the source endpoint's
at the source valuation. Each typing may type a tag variant of its endpoint,
as a variant link's endpoint is typed through the linked one's: a value-typing
memo returns the type of a variant (`vtypeVariant`), recorded for that
variant. -/
def TypeCohT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (bnd : Nat → CVal → Prop) (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg bnd θs θ → ArgBelow arg K → M ≤ K →
  ∀ x x' y y' S g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, ValComplete W x → ValComplete W y →
    ProvT W tr Δ arg bnd M x y S → (x' = x ∨ TagVariant W.ClassFits x x') →
    DerivesT W tr (Δ.rescope ps₁ sc₁) (.vtype g₁ x' t₁) n₁ →
    (y' = y ∨ TagVariant W.ClassFits y y') → DerivesT W tr (Δ.rescope ps₂ sc₂) (.vtype g₂ y' t₂) n₂ →
    ViewCertT.OK W tr Δ κ₁ t₁ S₁ → ViewCertT.OK W tr Δ κ₂ t₂ S₂ → κ₁.NoInst → κ₂.NoInst →
    κ₁.BindersComplete W → κ₂.BindersComplete W → CertWellLeveled W κ₁ t₁ → CertWellLeveled W κ₂ t₂ →
    Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂)) → Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)) →
    Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂)) → Disjoint (tr.supp S₂) (tr.supp S) →
    o = ⟨rankTypeCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩ →
    Interp W R Δ κ₁ θs t₁ X → Interp W R Δ κ₂ θ t₂ Y → X = Y

/-- **Inference coherence at instance `o`**: under valuations binding the
designations, two recorded inferences of one occurrence under linked complete
captures give types meaning equally through recorded Π-only certificates. A
λ type's two certificates are compared fibre by fibre, the fibres being two
inferences of the body under the
captures extended by the certificates' binders. -/
def InferCohT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (bnd : Nat → CVal → Prop) (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg bnd θs θ → ArgBelow arg K → M ≤ K →
  ∀ σ₁ σ₂ e g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ S n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, FragUnder W e →
    (∀ i, Mentions W e i → (σ₁.cell i).isSome) →
    (∀ i c, Mentions W e i → σ₁.cell i = some c → ValComplete W c) →
    (∀ i c, Mentions W e i → σ₂.cell i = some c → ValComplete W c) →
    CellsLinkedT W tr Δ arg bnd M (Mentions W e) σ₁ σ₂ S →
    DerivesT W tr (Δ.rescope ps₁ sc₁) (.infer g₁ σ₁ e t₁) n₁ →
    DerivesT W tr (Δ.rescope ps₂ sc₂) (.infer g₂ σ₂ e t₂) n₂ →
    ViewCertT.OK W tr Δ κ₁ t₁ S₁ → ViewCertT.OK W tr Δ κ₂ t₂ S₂ → κ₁.NoInst → κ₂.NoInst →
    κ₁.BindersComplete W → κ₂.BindersComplete W → CertWellLeveled W κ₁ t₁ → CertWellLeveled W κ₂ t₂ →
    Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂)) → Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)) →
    Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂)) → Disjoint (tr.supp S₂) (tr.supp S) →
    o = ⟨rankInferCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩ →
    Interp W R Δ κ₁ θs t₁ X → Interp W R Δ κ₂ θ t₂ Y → X = Y

/-- **Type coherence → body coherence at the link's nodes.** A body coherence
recording only nodes the type coherence reaches is below it: the support
does not grow, and the rank decreases. -/
theorem typeCoh_body_le {T : Trace} {L C : Finset Nat} (hC : ∀ i ∈ C, ∃ j ∈ L, T.Reach j i) :
    (supportOrder T).rel ⟨rankBody, C⟩ ⟨rankTypeCoh, L⟩ := by
  rcases Nat.lt_or_eq_of_le (Finset.card_le_card (Trace.supp_mono hC)) with h | h
  · exact Prod.Lex.left _ _ h
  · show Prod.Lex _ _ ((T.supp C).card, rankBody) ((T.supp L).card, rankTypeCoh)
    rw [h]
    exact Prod.Lex.right _ (show rankBody < rankTypeCoh by decide)

/-- **Type coherence → uniqueness of value types at the link's nodes.** A
uniqueness of value types recording only nodes the type coherence reaches is
below it: the support does not grow, and the rank decreases. -/
theorem typeCoh_join_le {T : Trace} {L C : Finset Nat} (hC : ∀ i ∈ C, ∃ j ∈ L, T.Reach j i) :
    (supportOrder T).rel ⟨rankJoin, C⟩ ⟨rankTypeCoh, L⟩ := by
  rcases Nat.lt_or_eq_of_le (Finset.card_le_card (Trace.supp_mono hC)) with h | h
  · exact Prod.Lex.left _ _ h
  · show Prod.Lex _ _ ((T.supp C).card, rankJoin) ((T.supp L).card, rankTypeCoh)
    rw [h]
    exact Prod.Lex.right _ (show rankJoin < rankTypeCoh by decide)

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
generic full inference of the body under complete captures denoting at the
source valuation, its recorded actual evaluation under linked complete
captures denoting at the actual valuation, and a recorded infer-only value
type of the result give equal meanings through certificates of the two types.
The generic inference and the observation are recorded independently of the
other evidence, as are the two certificates.

Certificates of λ types are Π certificates (`ViewCert.NoInst`): an
instantiation certificate means its code through the instantiated code's
fibre at an argument whose typing it does not record, so coherence through it
is not covered. The application body returning a closure needs it: its
generic type is the instantiation of the function's type at the argument,
and the generic run records only that instantiation, so the type's only
recorded certificate is an instantiation certificate; recording the
argument's checking evidence in that certificate, as `ArgCheckedT` does,
covers it. -/
def BodyCoherenceT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (bnd : Nat → CVal → Prop) (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg bnd θs θ → ArgBelow arg K → M ≤ K →
  ∀ σg σa b bt r τ S ng ne nv κbt κτ Sbt Sτ X Y, FragTerm W b →
    (∀ i, Mentions W b i → (σg.cell i).isSome) →
    (∀ i c, Mentions W b i → σg.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X) →
    (∀ i c, Mentions W b i → σa.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X) →
    CellsLinkedT W tr Δ arg bnd M (Mentions W b) σg σa S →
    DerivesT W tr Δ (.infer .full σg b bt) ng → DerivesT W tr Δ (.eval σa b r) ne →
    DerivesT W tr Δ (.vtype .io r τ) nv → ViewCertT.OK W tr Δ κbt bt Sbt → ViewCertT.OK W tr Δ κτ τ Sτ →
    κbt.NoInst → κτ.NoInst → κbt.BindersComplete W → κτ.BindersComplete W → CertWellLeveled W κbt bt →
    CertWellLeveled W κτ τ →
    Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))) →
    Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)) →
    Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ)) → Disjoint (tr.supp Sτ) (tr.supp S) →
    o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩ →
    Interp W R Δ κbt θs bt X → Interp W R Δ κτ θ τ Y → X = Y

/-- **The fragment's obligations and hypothesis families at one instance.** -/
structure FragAll (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (bnd : Nat → CVal → Prop) (M K : Nat) (cert : CVal → Prop) (θs θ : Valuation V) (o : SupInst) : Prop where
  interp : ProvInterpT W R Δ tr arg bnd M θs θ o
  typeCoh : TypeCohT W R Δ tr arg bnd M K θs θ o
  inferCoh : InferCohT W R Δ tr arg bnd M K θs θ o
  body : BodyCoherenceT W R Δ tr arg bnd M K θs θ o
  conv : ConvInterpT W R Δ tr θ cert o
  convSource : ConvInterpT W R Δ tr θs cert o
  typeJoin : TypeJoinT W R Δ tr θ cert o
  typeJoinSource : TypeJoinT W R Δ tr θs cert o
  infer : InferDenotesT W R Δ tr θs o
  inst : InstDenotesT W R Δ tr θs o

/-- **The fragment closes under the support order**, given each kind's step:
its claim at an instance, under every designation map and pair of
valuations, from every kind's claims strictly below it. Designations and
valuations, binder designations and level bounds vary along the order: a fibre comparison
designates its binder and binds both sides' rigid variables to one value,
above the bound. The hypothesis families enter
only through their steps, in the form a later case of the same induction
supplies. -/
theorem fragment_of_steps {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    (step : ∀ o, (∀ o', (supportOrder tr).rel o' o → ∀ arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o') →
      ∀ arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o) :
    ∀ o arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o :=
  fun o => (supportOrder tr).wf.induction o step

end Kernel.Proof.Nbe
