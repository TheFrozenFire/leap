import Proof.Nbe.Realize

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Typed provenance

Infer-only typing does not license eager evaluation
(`SemanticObstruction.lean`): the semantic theorems that evaluate take ghost
typing provenance instead. A term is ready when an actual full derivation
checked it under a source environment its captured environment instantiates; a
value is ready by typed constructor rules: an instance of a fully typed source
value, an application of a ready function to an argument ready at its checked
Π's domain, a projection of a ready structure, or a ready value at a convertible
type. Readiness is syntactic and independent of the model; `TypedRel` interprets
it.

A typing descriptor is a type code over source rigid variables together with the
values instantiating them, so the type a ready value has is the source's type
code, never re-evaluated at the instance. -/

universe v

/-- A typing descriptor: a type code, and the source rigid variables it may
mention with their domains and instantiating values, innermost first. -/
structure Descr where
  ty : CVal
  inst : List (Nat × CVal × CVal)

/-- The levels an instantiation binds. -/
def instLevels (ι : List (Nat × CVal × CVal)) : List Nat := ι.map (·.1)

/-- **Typed capture substitution.** Actual value `c` instantiates source value
`c₀` under `ι`: it is `c₀` itself, mentioning no instantiated variable; or `c₀`
is an instantiated variable and `c` its value; or both evaluate one term under
environments whose cells the term mentions instantiate each other, with one
universe substitution. -/
inductive CellInst (W : World) (Δ : Ctx) : List (Nat × CVal × CVal) → CVal → CVal → Prop
  | same {ι c} : (∀ k ∈ instLevels ι, c.Fresh k) → CellInst W Δ ι c c
  | var {ι k d a} : (k, d, a) ∈ ι → CellInst W Δ ι (.rigidVar k d) a
  | eval {ι σ₀ σ e c₀ c} : σ₀.subst = σ.subst →
      (∀ i a₀, Mentions W e i → σ₀.cell i = some a₀ → (σ.cell i).isSome) →
      (∀ i a₀ a, Mentions W e i → σ₀.cell i = some a₀ → σ.cell i = some a →
        CellInst W Δ ι a₀ a) →
      EvalD W Δ σ₀ e c₀ → EvalD W Δ σ e c → CellInst W Δ ι c₀ c

/-- The cells term `e` mentions in source environment `σ₀` are instantiated in
`σ`, under one universe substitution. -/
def EnvInst (W : World) (Δ : Ctx) (e : Std.U32) (ι : List (Nat × CVal × CVal))
    (σ₀ σ : CEnv) : Prop :=
  σ₀.subst = σ.subst ∧ (∀ i a₀, Mentions W e i → σ₀.cell i = some a₀ → (σ.cell i).isSome) ∧
    ∀ i a₀ a, Mentions W e i → σ₀.cell i = some a₀ → σ.cell i = some a → CellInst W Δ ι a₀ a

mutual

/-- **Ready values**, by typed constructor rules. -/
inductive ReadyVal (W : World) : Ctx → CVal → Descr → Prop
  /-- An instance of a source value with a full value typing, in any checking
  scope; rigid variables at their recorded types and checked closures among
  them. -/
  | inst {Δ v₀ v τ ι ps sc} : ReadyInst W Δ ι → VTypeD W (Δ.rescope ps sc) .full v₀ τ →
      CellInst W Δ ι v₀ v → ReadyVal W Δ v ⟨τ, ι⟩
  /-- A ready function applied to an argument ready at its checked Π's domain,
  at the fibre of the source argument the actual one instantiates. A function
  denoting the proof point is no exception. -/
  | app {Δ f a r T P D a₀ τ ι} : ReadyVal W Δ f ⟨T, ι⟩ → WhnfD W Δ T P → PiChecked W Δ ι P D →
      ReadyVal W Δ a ⟨D, ι⟩ → CellInst W Δ ι a₀ a → InstD W Δ P a₀ τ →
      Derives W Δ (.apply f a r) → ReadyVal W Δ r ⟨τ, ι⟩
  /-- A projection of a ready structure, typed at the source structure. -/
  | proj {Δ s s₀ st n i τ r ι ps sc} : ReadyVal W Δ s ⟨st, ι⟩ → CellInst W Δ ι s₀ s →
      ProjTypeD W (Δ.rescope ps sc) .full s₀ st n i τ → Derives W Δ (.project s n i r) →
      ReadyVal W Δ r ⟨τ, ι⟩
  /-- A ready value at a convertible type. -/
  | conv {Δ v τ τ' ι} : ReadyVal W Δ v ⟨τ, ι⟩ → ConvD W Δ τ τ' → ReadyVal W Δ v ⟨τ', ι⟩

/-- An instantiation of distinct source variables, each value ready at its
domain under the variables outside it. -/
inductive ReadyInst (W : World) : Ctx → List (Nat × CVal × CVal) → Prop
  | nil {Δ} : ReadyInst W Δ []
  | cons {Δ k d a ι} : ReadyInst W Δ ι → k ∉ instLevels ι → ReadyVal W Δ a ⟨d, ι⟩ →
      ReadyInst W Δ ((k, d, a) :: ι)

/-- **A checked Π of domain `D`.** An ordinary Π's domain is fully checked
as a type and evaluates to `D`, and its body is fully checked as a type under
every fresh variable of `D`. A lambda's type has a ready domain type and a fully
checked body under every fresh variable of it. -/
inductive PiChecked (W : World) : Ctx → List (Nat × CVal × CVal) → CVal → CVal → Prop
  | pi {Δ ι d σ b D dt u ps sc} : InferD W (Δ.rescope ps sc) .full σ d dt →
      WhnfD W Δ dt (.sort u) → EvalD W Δ σ d D →
      (∀ k, σ.Fresh k → D.Fresh k → ∃ ps sc bt u', InferD W (Δ.rescope ps sc) .full
        (σ.push (.rigidVar k D)) b bt ∧ WhnfD W Δ bt (.sort u')) →
      PiChecked W Δ ι (.pi d σ b) D
  | lamType {Δ ι D σ b S u} : ReadyVal W Δ D ⟨S, ι⟩ → WhnfD W Δ S (.sort u) →
      (∀ k, σ.Fresh k → D.Fresh k →
        ∃ ps sc β, InferD W (Δ.rescope ps sc) .full (σ.push (.rigidVar k D)) b β) →
      PiChecked W Δ ι (.lamType D σ b) D

end

/-- **A ready term**: an actual full derivation, in some checking scope,
infers its descriptor's type under a source environment the term's captured
environment instantiates by a ready instantiation. -/
def ReadyTerm (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (A : Descr) : Prop :=
  ∃ σ₀ ps sc, ReadyInst W Δ A.inst ∧ InferD W (Δ.rescope ps sc) .full σ₀ e A.ty ∧
    EnvInst W Δ e A.inst σ₀ σ

/-- A ready type: ready at a descriptor whose type reduces to a sort. -/
def ReadyType (W : World) (Δ : Ctx) (τ : CVal) : Prop :=
  ∃ S ι u, ReadyVal W Δ τ ⟨S, ι⟩ ∧ WhnfD W Δ S (.sort u)

/-! ## The typed relation -/

variable {V : Type v} [SetTheory V]

/-- The valuation of an instantiation's source variables: each bound to its
value's denotation. -/
inductive InstVal (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) :
    List (Nat × CVal × CVal) → Valuation V → Prop
  | nil : InstVal W R Δ θ [] θ
  | cons {ι θ' k d a x} : InstVal W R Δ θ ι θ' → ValDenotes W R Δ θ a x →
      InstVal W R Δ θ ((k, d, a) :: ι) (θ'.bind k d x)

/-- **The typed relation** interpreting readiness: value `v` denotes `x`, is
graded with satisfied leaves, and `x` lies in every view its descriptor's type
realizes under the descriptor's instantiated valuation. -/
def TypedRel (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (A : Descr) (v : CVal)
    (x : V) : Prop :=
  ValDenotes W R Δ θ v x ∧ ValGraded W R Δ θ v ∧ LeafSat W R Δ θ v ∧
    ∀ θ', InstVal W R Δ θ A.inst θ' → ∀ T, TypeRealizes W Δ R θ' A.ty T → x ∈ˢ T.meaning

/-- **Typed captures**: every captured cell denotes the corresponding value of
`ρ` and has satisfied leaves, and every cell term `e` mentions is ready and in
the typed relation at its descriptor. -/
def TypedCaptures (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  CellsDenote (ValDenotes W R Δ θ) σ ρ ∧ (∀ i a, σ.cell i = some a → LeafSat W R Δ θ a) ∧
    ∀ i a, Mentions W e i → σ.cell i = some a → ∃ A, ReadyVal W Δ a A ∧ TypedRel W R Δ θ A a (ρ i)

end Kernel.Proof.Nbe
