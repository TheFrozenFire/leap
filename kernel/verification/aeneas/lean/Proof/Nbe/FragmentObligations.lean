import Proof.Nbe.FragmentRename
import Proof.Nbe.SemanticSpec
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
Conversion soundness (`ConvInterpT`), the soundness of full inference
(`InferSoundT`) and of instantiation (`InstSoundT`), the coherence of a
produced value's observed type with its producer's (`OriginCohT`), and the
soundness of evaluation and of weak-head reduction of codes with a recorded
basis (`EvalSoundT`, `WhnfSoundT`) are the hypothesis families: stated at instances of the same order, so that a step of the same
well-founded induction supplies them from the obligations strictly below
(`FragAll`, `fragment_of_steps`). Every recorded derivation is supported:
its constants are clean in the declaration history (`TracedClean`). Typing
derivations and observations are recorded independently of the evidence they
are compared through: their supports are disjoint from it, as fresh recording
gives.

**Type coherence and body coherence.** A body coherence compares types of
linked values (its variable case, `TypeCohT`) strictly below: the generic
inference node is dropped and nothing else reaches it. A type coherence calls
no body coherence: a rigid argument's link carries the link from the generic
argument, compared by the same induction on links.

**Steps at equal support.** One step keeps the support and decreases only
the rank: interpretation → run soundness (`linkRun_le`).

A type coherence's calls of conversion soundness, on its certificates'
binder conversions and its links' recorded conversions, drop both typing
nodes, which nothing else reaches: they are strictly below. Conversion
soundness has the lowest rank, so a step proving it may call type
coherence, inference coherence, body coherence and link interpretation only
strictly below in support: at equal support none of them is below it.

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
def rankOriginCoh : Nat := 0
def rankEval : Nat := 0
def rankWhnf : Nat := 0
def rankTypeCoh : Nat := 1
def rankInferCoh : Nat := 1

/-- **Every recorded derivation is supported**: its constants are clean. -/
def TracedClean (history : Spec.DeclHistory) (W : World) (R : Reading V) (tr : Trace) : Prop :=
  ∀ Δ J n, DerivesT W tr Δ J n → ModelConstruction.CleanDerives history W R Δ J

/-- **The binder designations' types mean alike**: a designated rigid variable
and the other side's binder it is designated to have types meaning one set,
whenever both mean something. A fibre comparison designating two
certificates' binders establishes it from their recorded binder conversions
and the domains' common meaning. -/
def BinderTypes (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (θs θ : Valuation V) : Prop :=
  ∀ k A k' A', arg k A = some (.rigidVar k' A') → ∀ X Y, ValDenotes W R Δ θs A X →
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
    (M : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → ∀ x y S X Y, ValComplete W x → ValComplete W y → ProvT W tr Δ arg M x y S →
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
    (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg θs θ → ArgBelow arg K → M ≤ K →
  ∀ x x' y y' S g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, ValComplete W x → ValComplete W y →
    ProvT W tr Δ arg M x y S → (x' = x ∨ TagVariant W.ClassFits x x') →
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
    (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg θs θ → ArgBelow arg K → M ≤ K →
  ∀ σ₁ σ₂ e g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ S n₁ n₂ κ₁ κ₂ S₁ S₂ X Y, FragUnder W e →
    (∀ i, Mentions W e i → (σ₁.cell i).isSome) →
    (∀ i c, Mentions W e i → σ₁.cell i = some c → ValComplete W c) →
    (∀ i c, Mentions W e i → σ₂.cell i = some c → ValComplete W c) →
    CellsLinkedT W tr Δ arg M (Mentions W e) σ₁ σ₂ S →
    DerivesT W tr (Δ.rescope ps₁ sc₁) (.infer g₁ σ₁ e t₁) n₁ →
    DerivesT W tr (Δ.rescope ps₂ sc₂) (.infer g₂ σ₂ e t₂) n₂ →
    ViewCertT.OK W tr Δ κ₁ t₁ S₁ → ViewCertT.OK W tr Δ κ₂ t₂ S₂ → κ₁.NoInst → κ₂.NoInst →
    κ₁.BindersComplete W → κ₂.BindersComplete W → CertWellLeveled W κ₁ t₁ → CertWellLeveled W κ₂ t₂ →
    Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂)) → Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)) →
    Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂)) → Disjoint (tr.supp S₂) (tr.supp S) →
    o = ⟨rankInferCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩ →
    Interp W R Δ κ₁ θs t₁ X → Interp W R Δ κ₂ θ t₂ Y → X = Y

/-- **A type code's recorded source descriptor**, a certificate selecting its
meaning (`Interp`), with the trace nodes it records: the atom for a code that
is not a λ type; for a λ type, the checked source template its λ or closure
check records (`lamFull`, `vLamFull`): the domain, a binder level above the
code, and the full inference of the body under the binder at that level,
with its result's descriptor; for an instantiation result that is a λ type,
the recorded instantiation of a described λ type at an argument that is not
a λ type. -/
inductive TypeObsT (W : World) (tr : Trace) (Δ : Ctx) : CVal → ViewCert → Finset Nat → Prop
  | atom {τ} : ¬ τ.IsLamType → TypeObsT W tr Δ τ .atom ∅
  | lam {d : CVal} {σ σ' : CEnv} {b : Std.U32} {k : Nat} {bt : CVal} {B : ViewCert} {nb : Nat}
      {SB : Finset Nat} :
      ¬ d.IsLamType → σ.Below k → d.Below k →
      (∀ i, Mentions W b (i + 1) → σ.cell i = σ'.cell i) →
      DerivesT W tr Δ (.infer .full (σ.push (.rigidVar k d)) b bt) nb → TypeObsT W tr Δ bt B SB →
      TypeObsT W tr Δ (.lamType d σ' b) (.pi d k d bt .atom B) (insert nb SB)
  | inst {P : CVal} {cP : ViewCert} {a τ : CVal} {SP : Finset Nat} {n : Nat} :
      τ.IsLamType → P.IsLamType → TypeObsT W tr Δ P cP SP → ¬ a.IsLamType →
      DerivesT W tr Δ (.inst P a τ) n → TypeObsT W tr Δ τ (.inst P cP a) (insert n SP)

/-- A certificate's codes and binder levels are below `K`. -/
def ViewCert.LevelsBelow (K : Nat) : ViewCert → Prop
  | .atom => True
  | .pi D k A β dc bc => k < K ∧ D.Below K ∧ A.Below K ∧ β.Below K ∧ dc.LevelsBelow K ∧ bc.LevelsBelow K
  | .inst P cP a => P.Below K ∧ a.Below K ∧ cP.LevelsBelow K

/-- **A cell's origin recorded in the trace**, at depth `K`, with the nodes it
records: a binder assumption is a rigid variable below `K` at its complete
domain and records nothing; a produced value is the recorded evaluation of a
source term whose mentioned cells are complete, below `K` and have recorded
origins, and whose full inference and result descriptor are recorded, the
checked type and the descriptor's codes and binder levels below `K`; a
compared origin adds the recorded comparison of the origin's type with the
slot's domain. Every recorded origin has such a depth (`OriginT.mono`,
`ViewCert.exists_levelsBelow`). -/
inductive OriginT (W : World) (tr : Trace) (Δ : Ctx) (K : Nat) : Origin → CVal → Finset Nat → Prop
  | binder {k D} : k < K → D.Below k → ValComplete W D → OriginT W tr Δ K (.binder k D) (.rigidVar k D) ∅
  | produced {σ₀ : CEnv} {t : Std.U32} {ta : CVal} {κ : ViewCert} {Γ₀ : Nat → Origin} {a : CVal}
      {ni ne : Nat} {Sκ S₀ : Finset Nat} (Sc : Nat → Finset Nat) :
      DerivesT W tr Δ (.infer .full σ₀ t ta) ni → DerivesT W tr Δ (.eval σ₀ t a) ne →
      TypeObsT W tr Δ ta κ Sκ → ta.Below K → κ.LevelsBelow K →
      (∀ j c, Mentions W t j → σ₀.cell j = some c → ValComplete W c) →
      (∀ j c, Mentions W t j → σ₀.cell j = some c → c.Below K) →
      (∀ j c, Mentions W t j → σ₀.cell j = some c → OriginT W tr Δ K (Γ₀ j) c (Sc j)) →
      (∀ j, Mentions W t j → Sc j ⊆ S₀) →
      OriginT W tr Δ K (.produced σ₀ t ta κ Γ₀) a (insert ni (insert ne (Sκ ∪ S₀)))
  | compared {o D a S n} : OriginT W tr Δ K o a S → ConvEitherT W tr Δ D o.type n →
      OriginT W tr Δ K (.compared o D) a (insert n S)

/-- **Recorded environment evidence** at depth `K`: each cell a computation
demands is complete and has a recorded origin in `Γ`, within the support
`S`. -/
def EnvOriginT (W : World) (tr : Trace) (Δ : Ctx) (K : Nat) (demand : Nat → Prop) (σ : CEnv)
    (Γ : Nat → Origin) (S : Finset Nat) : Prop :=
  ∃ Sc : Nat → Finset Nat,
    (∀ i c, demand i → σ.cell i = some c → ValComplete W c ∧ OriginT W tr Δ K (Γ i) c (Sc i)) ∧
      ∀ i, demand i → Sc i ⊆ S

/-- **Nodes `S` are recorded before node `n`'s derivation**: before every node
`n` reaches. Recording order gives it: a derivation recorded in an extension
of a trace follows that trace's nodes (`Build.Ext.before`). -/
def Trace.Before (T : Trace) (S : Finset Nat) (n : Nat) : Prop :=
  ∀ j ∈ S, ∀ m ∈ T.supp {n}, j < m

/-- **Full inference at instance `o`** (hypothesis family): under recorded,
satisfied environment evidence in a satisfied frame, a recorded full
inference's type has a source descriptor recorded below the inference, whose
selected view exists, and a denotation of the inferred term is well-denoted
and a member of every selected view of it, which is graded. The instance
records the inference and its environment's origins, recorded before it. -/
def InferSoundT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ {history : Spec.DeclHistory} K σ e τ ρ n Γ Sσ, SemWorld history W R → FrameSat W R Δ θ →
    EnvOriginT W tr Δ K (Mentions W e) σ Γ Sσ → EnvSat W R Δ θ (Mentions W e) σ ρ Γ →
    DerivesT W tr Δ (.infer .full σ e τ) n → tr.Before Sσ n → o = ⟨rankInfer, insert n Sσ⟩ →
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y

/-- **Evaluation at instance `o`** (hypothesis family): a recorded
evaluation of a term whose full inference under the same captures is
recorded, under recorded, satisfied environment evidence recorded before the
inference, in a satisfied frame, gives a value with satisfied leaves denoting
every denotation of the term. The inference and the origins do not reach the
evaluation. -/
def EvalSoundT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ {history : Spec.DeclHistory} K σ e τ v ρ ni n Γ Sσ, SemWorld history W R → FrameSat W R Δ θ →
    EnvOriginT W tr Δ K (Mentions W e) σ Γ Sσ → EnvSat W R Δ θ (Mentions W e) σ ρ Γ →
    DerivesT W tr Δ (.infer .full σ e τ) ni → DerivesT W tr Δ (.eval σ e v) n →
    tr.Before Sσ ni → n ∉ tr.supp (insert ni Sσ) → o = ⟨rankEval, insert n (insert ni Sσ)⟩ →
    LeafSat W R Δ θ v ∧ ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y → ValDenotes W R Δ θ v y

/-- **How a code's meaning is established**: by its cell origin, or as the
type of a full inference of term `e` under `σ` whose cells have origins `Γ`. -/
inductive Basis where
  | origin (o : Origin)
  | inferred (σ : CEnv) (e : Std.U32) (Γ : Nat → Origin)

/-- **A code's basis recorded in the trace**, at depth `K`, with the
nodes it records: a recorded origin, or a recorded full inference whose
environment's origins are recorded before it. -/
inductive BasisT (W : World) (tr : Trace) (Δ : Ctx) (K : Nat) : Basis → CVal → Finset Nat → Prop
  | origin {o v S} : OriginT W tr Δ K o v S → BasisT W tr Δ K (.origin o) v S
  | inferred {σ e Γ v ni Sσ} : DerivesT W tr Δ (.infer .full σ e v) ni →
      EnvOriginT W tr Δ K (Mentions W e) σ Γ Sσ → tr.Before Sσ ni →
      BasisT W tr Δ K (.inferred σ e Γ) v (insert ni Sσ)

/-- **A basis's semantic satisfaction** at a code meaning `x`: a cell
denoting `x` with satisfied leaves and origin, or an inferred type denoting
`x` under satisfied environment evidence. -/
def BasisSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Basis → CVal → V → Prop
  | .origin o, v, x => ValDenotes W R Δ θ v x ∧ LeafSat W R Δ θ v ∧ OriginSat W R Δ θ o v x
  | .inferred σ e Γ, v, x => ValDenotes W R Δ θ v x ∧ ∃ ρ, EnvSat W R Δ θ (Mentions W e) σ ρ Γ

/-- **Weak-head reduction at instance `o`** (hypothesis family): a recorded
weak-head reduction of a code whose meaning is established by a recorded,
satisfied basis, in a satisfied frame, gives a code with the same
meaning, unless that meaning is the proof point. The basis does not reach
the reduction. -/
def WhnfSoundT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ {history : Spec.DeclHistory} K p v r x n S, SemWorld history W R → FrameSat W R Δ θ →
    BasisT W tr Δ K p v S → BasisSat W R Δ θ p v x → x ≠ pt → DerivesT W tr Δ (.whnf v r) n →
    n ∉ tr.supp S → o = ⟨rankWhnf, insert n S⟩ → ValDenotes W R Δ θ r x

/-- **Origin–observation coherence at instance `o`** (hypothesis family): a
produced value's recorded full value type, with a descriptor recorded below
it, is described as its producer's checked type is: when the producer's
descriptor selects graded views, the observation's descriptor selects one, and
every view it selects is graded and means what the producer's views mean. The
origin is recorded before the observation. -/
def OriginCohT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ {history : Spec.DeclHistory} K σ₀ t ta κ Γ₀ a S τ m κτ Sτ, SemWorld history W R → FrameSat W R Δ θ →
    OriginT W tr Δ K (.produced σ₀ t ta κ Γ₀) a S → DerivesT W tr Δ (.vtype .full a τ) m →
    TypeObsT W tr Δ τ κτ Sτ → tr.supp Sτ ⊆ tr.supp {m} → tr.Before S m →
    o = ⟨rankOriginCoh, insert m (S ∪ Sτ)⟩ →
    (∃ T, ViewDen W R Δ κ θ ta T) → (∀ T, ViewDen W R Δ κ θ ta T → T.Graded) →
    (∃ T', ViewDen W R Δ κτ θ τ T') ∧
      ∀ T T', ViewDen W R Δ κ θ ta T → ViewDen W R Δ κτ θ τ T' → T'.Graded ∧ T'.meaning = T.meaning

/-- **Instantiation at instance `o`** (hypothesis family): a recorded
instantiation at an argument with a recorded, satisfied origin, denoting `x`
in the instantiated code's domain, in a satisfied frame. An ordinary Π
closure, with recorded and satisfied captures for the cells its terms
mention, instantiates to a type denoting its body term's denotation at `x`;
a described λ type instantiates to a type that is not a λ type denoting its
descriptor's fibre at `x`. The instance records the instantiation, the
argument's origin and the closure's captures or the λ type's descriptor. -/
def InstSoundT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (θ : Valuation V) (o : SupInst) :
    Prop :=
  ∀ {history : Spec.DeclHistory} K P a τ n oa Sa x, SemWorld history W R → FrameSat W R Δ θ →
    DerivesT W tr Δ (.inst P a τ) n → OriginT W tr Δ K oa a Sa → ValDenotes W R Δ θ a x →
    LeafSat W R Δ θ a → OriginSat W R Δ θ oa a x →
    (∀ d σ b ρ Γ Sσ, P = .pi d σ b → EnvOriginT W tr Δ K (ClosureMentions W d b) σ Γ Sσ →
      EnvSat W R Δ θ (ClosureMentions W d b) σ ρ Γ →
      (∃ D, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D ∧ x ∈ˢ D) → o = ⟨rankInst, insert n (Sa ∪ Sσ)⟩ →
      (∃ Y, ValDenotes W R Δ θ τ Y) ∧
        ∀ Y, ValDenotes W R Δ θ τ Y → TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b Y) ∧
    ∀ d σ b cP SP code D B, P = .lamType d σ b → TypeObsT W tr Δ P cP SP →
      ViewDen W R Δ cP θ P (.pi code D B) → x ∈ˢ D → ¬ τ.IsLamType → o = ⟨rankInst, insert n (Sa ∪ SP)⟩ →
      (∃ Y, ValDenotes W R Δ θ τ Y) ∧ ∀ Y, ValDenotes W R Δ θ τ Y → Y = (B x).meaning

/-- **Typing coherence of a closure body at instance `o`**: a recorded
generic inference of the body, of either grade and in any universe-parameter
scope, under complete fragment
values denoting at the source valuation, its recorded actual evaluation under
linked complete captures denoting at the actual valuation, and a recorded
infer-only value type of the result give equal meanings through certificates
of the two types. The generic inference and the observation are recorded
independently of the other evidence, as are the two certificates.

Certificates of λ types are Π certificates (`ViewCert.NoInst`). An
application's generic type is the instantiation of the function's λ type at
the generic argument, the infer-only inference of the closure's body under
it: the closure's body is compared under the generic argument, through the
same certificates. The generic captures are fragment values (`FragVal`), so
a function variable's type, a sort, a rigid variable or a closure, is never
Π-like and only closures are applied; applying a variable of Π type, which
compares instantiations across Π conversions, belongs to the full theorem. -/
def BodyCoherenceT (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (arg : Nat → CVal → Option CVal)
    (M K : Nat) (θs θ : Valuation V) (o : SupInst) : Prop :=
  Binds W R Δ arg M θs θ → BinderTypes W R Δ arg θs θ → ArgBelow arg K → M ≤ K →
  ∀ σg σa b g ps sc bt r τ S ng ne nv κbt κτ Sbt Sτ X Y, FragTerm W b →
    (∀ i, Mentions W b i → (σg.cell i).isSome) →
    (∀ i c, Mentions W b i → σg.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X) →
    (∀ i c, Mentions W b i → σg.cell i = some c → FragVal W c) →
    (∀ i c, Mentions W b i → σa.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X) →
    CellsLinkedT W tr Δ arg M (Mentions W b) σg σa S →
    DerivesT W tr (Δ.rescope ps sc) (.infer g σg b bt) ng → DerivesT W tr Δ (.eval σa b r) ne →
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
    (M K : Nat) (cert : CVal → Prop) (θs θ : Valuation V) (o : SupInst) : Prop where
  interp : ProvInterpT W R Δ tr arg M θs θ o
  typeCoh : TypeCohT W R Δ tr arg M K θs θ o
  inferCoh : InferCohT W R Δ tr arg M K θs θ o
  body : BodyCoherenceT W R Δ tr arg M K θs θ o
  conv : ConvInterpT W R Δ tr θ cert o
  convSource : ConvInterpT W R Δ tr θs cert o
  typeJoin : TypeJoinT W R Δ tr θ cert o
  typeJoinSource : TypeJoinT W R Δ tr θs cert o
  infer : InferSoundT W R Δ tr θs o
  inst : InstSoundT W R Δ tr θs o
  originCoh : OriginCohT W R Δ tr θs o
  eval : EvalSoundT W R Δ tr θs o
  whnf : WhnfSoundT W R Δ tr θs o

/-- **The fragment closes under the support order**, given each kind's step:
its claim at an instance, under every designation map and pair of
valuations, from every kind's claims strictly below it. Designations and
valuations and level bounds vary along the order: a fibre comparison
designates its binder and binds both sides' rigid variables to one value,
above the bound. The hypothesis families enter
only through their steps, in the form a later case of the same induction
supplies. -/
theorem fragment_of_steps {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    (step : ∀ o, (∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o') →
      ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o) :
    ∀ o arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o :=
  fun o => (supportOrder tr).wf.induction o step

end Kernel.Proof.Nbe
