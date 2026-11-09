import Proof.Nbe.Realize
import Proof.Nbe.SemanticCert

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

A typing descriptor is the type a ready value has as its source fixes it: a
type term under its captured environment, or a type code, over source rigid
variables together with their instantiating values. Two evaluations of one type
term are one descriptor; a descriptor's codes are related to it by evaluation
where a code is needed. -/

universe v

/-- The type a typing descriptor fixes: a type term under its captured
environment, or a type code. -/
inductive DescrTy where
  | term (σ : CEnv) (t : Std.U32)
  | code (τ : CVal) (κ : ViewCert)

/-- `c` is a code of the descriptor type: an evaluation of its term, or its code. -/
def DescrTy.Code (W : World) (Δ : Ctx) : DescrTy → CVal → Prop
  | .term σ t, c => EvalD W Δ σ t c
  | .code τ _, c => c = τ

/-- A source rigid variable and its instantiating value: the variable's level,
its recorded type, that type's descriptor, and the value. -/
structure InstEntry where
  level : Nat
  dom : CVal
  ty : DescrTy
  val : CVal

/-- An instantiation of source rigid variables, innermost first. -/
abbrev Inst := List InstEntry

/-- A typing descriptor: its type, over the source variables of its
instantiation. -/
structure Descr where
  ty : DescrTy
  inst : Inst

/-- The levels an instantiation binds. -/
def instLevels (ι : Inst) : List Nat := ι.map (·.level)

/-- **Typed capture substitution.** Actual value `c` instantiates source value
`c₀` under `ι`: it is `c₀` itself, mentioning no instantiated variable; or `c₀`
is an instantiated variable and `c` its value; or both evaluate one term under
environments whose cells the term mentions instantiate each other, with one
universe substitution. -/
inductive CellInst (W : World) (Δ : Ctx) : Inst → CVal → CVal → Prop
  | same {ι c} : (∀ k ∈ instLevels ι, c.Fresh k) → CellInst W Δ ι c c
  | var {ι k d A a} : ⟨k, d, A, a⟩ ∈ ι → CellInst W Δ ι (.rigidVar k d) a
  | eval {ι σ₀ σ e c₀ c} : σ₀.subst = σ.subst →
      (∀ i a₀, Mentions W e i → σ₀.cell i = some a₀ → (σ.cell i).isSome) →
      (∀ i a₀ a, Mentions W e i → σ₀.cell i = some a₀ → σ.cell i = some a →
        CellInst W Δ ι a₀ a) →
      EvalD W Δ σ₀ e c₀ → EvalD W Δ σ e c → CellInst W Δ ι c₀ c

/-- The cells term `e` mentions in source environment `σ₀` are instantiated in
`σ`, under one universe substitution. -/
def EnvInst (W : World) (Δ : Ctx) (e : Std.U32) (ι : Inst) (σ₀ σ : CEnv) : Prop :=
  σ₀.subst = σ.subst ∧ (∀ i a₀, Mentions W e i → σ₀.cell i = some a₀ → (σ.cell i).isSome) ∧
    ∀ i a₀ a, Mentions W e i → σ₀.cell i = some a₀ → σ.cell i = some a → CellInst W Δ ι a₀ a

mutual

/-- **Ready values**, by typed constructor rules. -/
inductive ReadyVal (W : World) : Ctx → CVal → Descr → Prop
  /-- An instance of a source value with a full value typing, in any checking
  scope; rigid variables at their recorded types and checked closures among
  them. -/
  | inst {Δ v₀ v τ κ w ι ps sc} : ReadyInst W Δ ι → VTypeD W (Δ.rescope ps sc) .full v₀ τ →
      ViewCert.OK W Δ κ τ w → CellInst W Δ ι v₀ v → ReadyVal W Δ v ⟨.code τ κ, ι⟩
  /-- A value ready at an evaluation of a type term is ready at the term. -/
  | code {Δ v τ κ σ t ι} : ReadyVal W Δ v ⟨.code τ κ, ι⟩ → EvalD W Δ σ t τ → ReadyVal W Δ v ⟨.term σ t, ι⟩
  /-- A ready function applied to an argument ready at its checked Π's domain,
  at the fibre of the source argument the actual one instantiates. A function
  denoting the proof point is no exception. -/
  | app {Δ f a r A T P Ad a₀ τ κP w ι} : ReadyVal W Δ f ⟨A, ι⟩ → A.Code W Δ T → WhnfD W Δ T P →
      PiChecked W Δ ι P Ad → ReadyVal W Δ a ⟨Ad, ι⟩ → CellInst W Δ ι a₀ a →
      InstD W Δ P a₀ τ → ViewCert.OK W Δ (.inst P κP a₀) τ w → Derives W Δ (.apply f a r) →
      ReadyVal W Δ r ⟨.code τ (.inst P κP a₀), ι⟩
  /-- A projection of a ready structure, typed at the source structure. -/
  | proj {Δ s s₀ A st n i τ κ w r ι ps sc} : ReadyVal W Δ s ⟨A, ι⟩ → A.Code W Δ st →
      CellInst W Δ ι s₀ s → ProjTypeD W (Δ.rescope ps sc) .full s₀ st n i τ → ViewCert.OK W Δ κ τ w →
      Derives W Δ (.project s n i r) → ReadyVal W Δ r ⟨.code τ κ, ι⟩
  /-- A ready value at a convertible type, converted in either orientation. -/
  | conv {Δ v A τ τ' κ w ι} : ReadyVal W Δ v ⟨A, ι⟩ → A.Code W Δ τ → (ConvD W Δ τ τ' ∨ ConvD W Δ τ' τ) →
      ViewCert.OK W Δ κ τ' w → ReadyVal W Δ v ⟨.code τ' κ, ι⟩

/-- An instantiation of distinct source variables, each recorded type a code
of its descriptor and each value ready at that descriptor under the variables
outside it. -/
inductive ReadyInst (W : World) : Ctx → Inst → Prop
  | nil {Δ} : ReadyInst W Δ []
  | cons {Δ e ι} : ReadyInst W Δ ι → e.level ∉ instLevels ι → e.ty.Code W Δ e.dom →
      ReadyVal W Δ e.val ⟨e.ty, ι⟩ → ReadyInst W Δ (e :: ι)

/-- **A checked Π with domain descriptor `Ad`.** An ordinary Π's domain term
is fully checked as a type, and its body fully checked as a type under a fresh
variable of an evaluation of the domain; the domain descriptor is the domain
term. A lambda's type has a domain ready at a sort and a fully checked body
under a fresh variable of it. -/
inductive PiChecked (W : World) : Ctx → Inst → CVal → DescrTy → Prop
  | pi {Δ ι d σ b dt u D k bt u' ps sc ps' sc'} : InferD W (Δ.rescope ps sc) .full σ d dt →
      WhnfD W Δ dt (.sort u) → EvalD W Δ σ d D → σ.Fresh k → D.Fresh k →
      InferD W (Δ.rescope ps' sc') .full (σ.push (.rigidVar k D)) b bt →
      WhnfD W Δ bt (.sort u') → PiChecked W Δ ι (.pi d σ b) (.term σ d)
  | lamType {Δ ι D σ b u k β ps sc} : ReadyVal W Δ D ⟨.code (.sort u) .atom, ι⟩ → ¬ D.IsLamType →
      σ.Fresh k → D.Fresh k → InferD W (Δ.rescope ps sc) .full (σ.push (.rigidVar k D)) b β →
      PiChecked W Δ ι (.lamType D σ b) (.code D .atom)

end

/-- **A ready term**: an actual full derivation, in some checking scope,
infers type `τ` under a source environment the term's captured environment
instantiates by the ready instantiation `ι`. -/
def ReadyTerm (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) (ι : Inst) : Prop :=
  ∃ σ₀ ps sc, ReadyInst W Δ ι ∧ InferD W (Δ.rescope ps sc) .full σ₀ e τ ∧ EnvInst W Δ e ι σ₀ σ

/-- A ready type: ready at a sort. -/
def ReadyType (W : World) (Δ : Ctx) (τ : CVal) : Prop :=
  ∃ u ι, ReadyVal W Δ τ ⟨.code (.sort u) .atom, ι⟩

/-! ## The typed relation -/

variable {V : Type v} [SetTheory V]

/-- The valuation of an instantiation's source variables: each bound, at its
recorded type, to its value's denotation. -/
inductive InstVal (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) :
    Inst → Valuation V → Prop
  | nil : InstVal W R Δ θ [] θ
  | cons {ι θ' e x} : InstVal W R Δ θ ι θ' → ValDenotes W R Δ θ e.val x →
      InstVal W R Δ θ (e :: ι) (θ'.bind e.level e.dom x)

/-- The meaning of a descriptor type: its term's denotation under the
denotations of the captured cells it mentions, or its code's meaning through its certificate. -/
def DescrTy.Den (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : DescrTy → V → Prop
  | .term σ t, X => ∃ ρ, (∀ i a, Mentions W t i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) ∧
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ t X
  | .code τ κ, X => Interp W R Δ κ θ τ X

/-- **The typed relation** interpreting readiness: value `v` denotes `x`, is
graded with satisfied leaves, and `x` lies in its descriptor type's meaning
under the descriptor's instantiated valuation. -/
def TypedRel (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (A : Descr) (v : CVal)
    (x : V) : Prop :=
  ValDenotes W R Δ θ v x ∧ ValGraded W R Δ θ v ∧ LeafSat W R Δ θ v ∧
    ∀ θ', InstVal W R Δ θ A.inst θ' → ∀ X, A.ty.Den W R Δ θ' X → x ∈ˢ X

/-- **Satisfied readiness**: ready at `A`, with every instantiating value's
leaves satisfied. The instantiating values are ready at their descriptors under
the same instantiation, so this covers them recursively. -/
def ReadySat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (v : CVal) (A : Descr) :
    Prop :=
  ReadyVal W Δ v A ∧ ∀ e ∈ A.inst, LeafSat W R Δ θ e.val

/-- A satisfied ready type: satisfied-ready at a sort. -/
def ReadyTypeSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (τ : CVal) : Prop :=
  ∃ u ι, ReadySat W R Δ θ τ ⟨.code (.sort u) .atom, ι⟩

/-- The values a computation can reach inside value `v`: its spine arguments,
the captured cells its closure's terms mention, and a lambda type's domain. -/
inductive SubVal (W : World) : CVal → CVal → Prop
  | arg {h es a} : CElim.app a ∈ es → SubVal W (.neutral h es) a
  | lam {d σ b i c} : ClosureMentions W d b i → σ.cell i = some c → SubVal W (.lam d σ b) c
  | pi {d σ b i c} : ClosureMentions W d b i → σ.cell i = some c → SubVal W (.pi d σ b) c
  | lamTypeDom {d σ b} : SubVal W (.lamType d σ b) d
  | lamTypeEnv {d σ b i c} : Mentions W b (i + 1) → σ.cell i = some c → SubVal W (.lamType d σ b) c

/-- **Goodness**, the logical relation: a value is graded with satisfied leaves,
denotes, and is satisfied-ready at a descriptor whose typed relation every
denotation is in; a closure's body is ready under its environment extended by
every argument ready at its domain; and every value it reaches is good. It is
defined by the code's finite structure, independently of the semantic
theorems. -/
inductive Good (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : CVal → Prop
  | mk {v} : ValGraded W R Δ θ v → LeafSat W R Δ θ v → (∃ x, ValDenotes W R Δ θ v x) →
      (∃ A, ReadySat W R Δ θ v A ∧ ∀ x, ValDenotes W R Δ θ v x → TypedRel W R Δ θ A v x) →
      (∀ d σ b, v = .lam d σ b → ∀ a ι, ReadyVal W Δ a ⟨.term σ d, ι⟩ →
        ∃ τ ι', ReadyTerm W Δ (σ.push a) b τ ι') →
      (∀ c, SubVal W v c → Good W R Δ θ c) → Good W R Δ θ v

/-- **Ready captures**: every cell term `e` mentions denotes the corresponding
value of `ρ`, has satisfied leaves, and is satisfied-ready and in the typed
relation at its descriptor. -/
def ReadyCaptures (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  (∀ i a, Mentions W e i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) ∧
    (∀ i a, Mentions W e i → σ.cell i = some a → LeafSat W R Δ θ a) ∧
    ∀ i a, Mentions W e i → σ.cell i = some a → ∃ A, ReadySat W R Δ θ a A ∧ TypedRel W R Δ θ A a (ρ i)

/-- **Typed captures**: ready captures that are good. -/
def TypedCaptures (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (σ : CEnv)
    (e : Std.U32) (ρ : Nat → V) : Prop :=
  ReadyCaptures W R Δ θ σ e ρ ∧ ∀ i a, Mentions W e i → σ.cell i = some a → Good W R Δ θ a

end Kernel.Proof.Nbe
