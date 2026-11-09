import Proof.Nbe.DerivesCases
import Proof.Nbe.BetaCompatible

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The joint motive

The fundamental theorem is one induction over successful executions
(`Derives.induction`), whose motive `Form.Joint` has one clause per judgment
form. Typing enters as premises: a term is evaluated soundly when a full source
derivation checked it under a source environment whose rigid variables the
valuation binds to the actual cells' denotations (`EnvMatch`). The clauses
carry three invariants beside soundness:

- **closures with provenance** (`Sat`, `ClosureProv`): every closure a value
  reaches was created from a fully checked λ under a matching environment, so
  β can evaluate its body soundly by the evaluation clause of the body's
  evaluation;
- **the β invariant** (`ClosureAt`): a closure that is the value of a term of
  type `τ` has its own domain equal to the domain of every Π-like weak head
  reduct of `τ`; with the argument check this is `OwnDomain` at every β;
- **head-normal-form determinacy** (`Corr`, in the `whnf` clause): two weak
  head reductions of one code that both reach head-final codes correspond,
  which is what makes the β invariant hold for every reduct.

Reduction and conversion follow con-leche's `RedSem`/`DefEqSem` (equality away
from the proof point). Instantiation states its result semantically, through
the Π-like code's own fibre (`Fibre`), so a lambda type's instantiation needs
no injectivity of sorts. Clauses stated as `True` are provisional: they are
strengthened when a case that consumes them is discharged, as listed in
`Proof/Nbe/README.md`. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A source environment matches an actual one at valuation `θ` on the cells
`mentions` selects: one universe substitution, and every mentioned source cell
has an actual counterpart of the same denotations, the source cell's leaves
satisfied (so a source rigid variable's value lies in its type). -/
def EnvMatch (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (mentions : Nat → Prop)
    (σ₀ σ : CEnv) : Prop :=
  σ₀.subst = σ.subst ∧ ∀ i c₀, mentions i → σ₀.cell i = some c₀ → LeafSat W R Δ θ c₀ ∧
    ∃ c, σ.cell i = some c ∧ ∀ y, ValDenotes W R Δ θ c y ↔ ValDenotes W R Δ θ c₀ y

/-- **Closure provenance**: the closure `lam d σ b` comes from a λ whose domain
was checked as a type and whose body was fully checked under a fresh variable of
the domain, under a source environment matching `σ` on what the closure
mentions. -/
def ClosureProv (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (d : Std.U32) (σ : CEnv)
    (b : Std.U32) : Prop :=
  ∃ σ₀ ps sc ps' sc' dt u D₀ k τb, InferD W (Δ.rescope ps sc) .full σ₀ d dt ∧
    WhnfD W Δ dt (.sort u) ∧ EvalD W Δ σ₀ d D₀ ∧ σ₀.Below k ∧ D₀.Below k ∧
    InferD W (Δ.rescope ps' sc') .full (σ₀.push (.rigidVar k D₀)) b τb ∧
    EnvMatch W R Δ θ (ClosureMentions W d b) σ₀ σ

/-- **Satisfied values**: denoting, graded, with satisfied leaves; closures with
provenance; hereditarily over the values a computation can reach. -/
inductive Sat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : CVal → Prop
  | mk {v} : (∃ x, ValDenotes W R Δ θ v x) → ValGraded W R Δ θ v → LeafSat W R Δ θ v →
      (∀ d σ b, v = .lam d σ b → ClosureProv W R Δ θ d σ b) →
      (∀ c, SubVal W v c → Sat W R Δ θ c) → Sat W R Δ θ v

/-- **The β invariant** at type `τ`: if `v` is a closure, its own domain is the
domain of every Π-like weak head reduct of `τ`. -/
def ClosureAt (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (v τ : CVal) : Prop :=
  ∀ d σ b, v = .lam d σ b → ∀ P DP S, WhnfD W Δ τ P → IsPi P → Derives W Δ (.dom P DP) →
    ValDenotes W R Δ θ DP S → ∀ z, z ∈ˢ S → OwnDomain W R Δ θ d σ b z

/-- A code no weak head step changes the head of: Π-like, λ, sort, literal,
constructor-headed, or a neutral that cannot step. -/
def HeadFinal (W : World) (Δ : Ctx) (r : CVal) : Prop :=
  IsPi r ∨ IsLam r ∨ (∃ u, r = .sort u) ∨ (∃ k, r = .nat k) ∨ (∃ e, r = .str e) ∨ IsCtorV r ∨
    (r.IsNeutral ∧ ∀ r', ¬ Derives W Δ (.step r r'))

/-- Two head-final codes **correspond**: one shape and one head or term, with
mentioned cells and spine arguments of equal denotations, and a lambda type's
domains of equal denotations. -/
def Corr (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (r r' : CVal) : Prop :=
  let cellsEq (m : Nat → Prop) (σ σ' : CEnv) : Prop := σ.subst = σ'.subst ∧
    ∀ i c c', m i → σ.cell i = some c → σ'.cell i = some c' →
      ∀ y, ValDenotes W R Δ θ c y ↔ ValDenotes W R Δ θ c' y
  (∃ d σ σ' b, r = .lam d σ b ∧ r' = .lam d σ' b ∧ cellsEq (ClosureMentions W d b) σ σ') ∨
  (∃ d σ σ' b, r = .pi d σ b ∧ r' = .pi d σ' b ∧ cellsEq (ClosureMentions W d b) σ σ') ∨
  (∃ D D' σ σ' b, r = .lamType D σ b ∧ r' = .lamType D' σ' b ∧
    (∀ y, ValDenotes W R Δ θ D y ↔ ValDenotes W R Δ θ D' y) ∧
    cellsEq (fun i => Mentions W b (i + 1)) σ σ') ∨
  (∃ u, r = .sort u ∧ r' = .sort u) ∨ (∃ k, r = .nat k ∧ r' = .nat k) ∨
  (∃ e, r = .str e ∧ r' = .str e) ∨
  (∃ h h' es es', r = .neutral h es ∧ r' = .neutral h' es' ∧ SameHead h h' ∧
    ∀ y, ValDenotes W R Δ θ r y ↔ ValDenotes W R Δ θ r' y)

/-- The own fibre of a Π-like code at `z`: an ordinary Π's body read at `z`, a
lambda type's realized fibre at `z`. -/
def Fibre (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (P : CVal) (z y : V) : Prop :=
  (∃ d σ b ρ, P = .pi d σ b ∧
    (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) ∧
    TermDen R (σ.subst θ.φ) (θ.free Δ) (push z ρ) b y) ∨
  (∃ code D B, TypeRealizes W Δ R θ P (.pi code D B) ∧ y = (B z).meaning)

/-! ## The clauses -/

/-- **Evaluation**: a fully checked term under a matching environment of
satisfied cells evaluates to a satisfied value denoting the term, at which the
β invariant holds for the term's type. -/
def EvalClause (W : World) (R : Reading V) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ σ₀ ps sc τ ρ y, SemWorld history W R → FrameSat W R Δ θ →
    InferD W (Δ.rescope ps sc) .full σ₀ e τ → EnvMatch W R Δ θ (Mentions W e) σ₀ σ →
    (∀ i c, Mentions W e i → σ.cell i = some c → Sat W R Δ θ c ∧ ValDenotes W R Δ θ c (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
    Sat W R Δ θ v ∧ ValDenotes W R Δ θ v y ∧ ClosureAt W R Δ θ v τ

/-- **Application**: a satisfied function applied to a satisfied argument in its
own domain gives a satisfied result denoting the application. -/
def ApplyClause (W : World) (R : Reading V) (Δ : Ctx) (F A r : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ f z, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ F → Sat W R Δ θ A →
    ValDenotes W R Δ θ F f → ValDenotes W R Δ θ A z →
    (∀ d σ b, F = .lam d σ b → OwnDomain W R Δ θ d σ b z) →
    Sat W R Δ θ r ∧ ValDenotes W R Δ θ r (app f z)

/-- **Weak head reduction**: away from the proof point, a satisfied code reduces
to a satisfied code of the same denotation; and any two head-final reducts
correspond. -/
def WhnfClause (W : World) (R : Reading V) (Δ : Ctx) (a r : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ x, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ a → ValDenotes W R Δ θ a x → x ≠ pt →
    Sat W R Δ θ r ∧ ValDenotes W R Δ θ r x ∧
      ∀ r', WhnfD W Δ a r' → HeadFinal W Δ r → HeadFinal W Δ r' → Corr W R Δ θ r r'

/-- **One reduction step**, as `WhnfClause` without determinacy. -/
def StepClause (W : World) (R : Reading V) (Δ : Ctx) (a r : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ x, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ a → ValDenotes W R Δ θ a x → x ≠ pt →
    Sat W R Δ θ r ∧ ValDenotes W R Δ θ r x

/-- **Conversion and congruence**: satisfied codes the kernel identifies have
equal denotations away from the proof point. -/
def ConvClause (W : World) (R : Reading V) (Δ : Ctx) (a b : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ x y, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ a → Sat W R Δ θ b →
    ValDenotes W R Δ θ a x → ValDenotes W R Δ θ b y → x ≠ pt → y ≠ pt → x = y

/-- **Instantiation**: a satisfied Π-like code instantiated at a satisfied
argument in the meaning of its domain gives a satisfied type denoting its own
fibre there. -/
def InstClause (W : World) (R : Reading V) (Δ : Ctx) (P a τ : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ z, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ P → Sat W R Δ θ a →
    ValDenotes W R Δ θ a z → (∀ D S, Derives W Δ (.dom P D) → ValDenotes W R Δ θ D S → z ∈ˢ S) →
    Sat W R Δ θ τ ∧ ∀ y, Fibre W R Δ θ P z y → ValDenotes W R Δ θ τ y

/-- **Inference** of a fully checked term under a matching environment: the
inferred type is satisfied, and its every denotation contains the term's. -/
def InferClause (W : World) (R : Reading V) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) :
    Prop :=
  ∀ {history : Spec.DeclHistory} θ σ₀ ps sc τ₀ ρ y, SemWorld history W R → FrameSat W R Δ θ →
    InferD W (Δ.rescope ps sc) .full σ₀ e τ₀ → EnvMatch W R Δ θ (Mentions W e) σ₀ σ →
    (∀ i c, Mentions W e i → σ.cell i = some c → Sat W R Δ θ c ∧ ValDenotes W R Δ θ c (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
    Sat W R Δ θ τ ∧ ∀ X, ValDenotes W R Δ θ τ X → y ∈ˢ X

/-- **Value typing**: a satisfied value's derived type is satisfied and contains
its denotation. -/
def VTypeClause (W : World) (R : Reading V) (Δ : Ctx) (a τ : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ x, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ a → ValDenotes W R Δ θ a x →
    Sat W R Δ θ τ ∧ ∀ X, ValDenotes W R Δ θ τ X → x ∈ˢ X

/-- **Domains**: the domain of a satisfied Π-like code or closure is satisfied. -/
def DomClause (W : World) (R : Reading V) (Δ : Ctx) (P D : CVal) : Prop :=
  ∀ {history : Spec.DeclHistory} θ, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ P → Sat W R Δ θ D

/-- **The joint motive**, by judgment form. -/
def Form.Joint (W : World) (R : Reading V) (Δ : Ctx) : Form → Prop
  | .eval σ e v => EvalClause W R Δ σ e v
  | .apply F A r => ApplyClause W R Δ F A r
  | .applyElims F es r => ∀ {history : Spec.DeclHistory} θ, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ F →
      (∀ a, CElim.app a ∈ es → Sat W R Δ θ a) → Sat W R Δ θ r
  | .project s _ _ r => ∀ {history : Spec.DeclHistory} θ, SemWorld history W R → FrameSat W R Δ θ → Sat W R Δ θ s → Sat W R Δ θ r
  | .whnf a r => WhnfClause W R Δ a r
  | .step a r => StepClause W R Δ a r
  | .conv a b => ConvClause W R Δ a b
  | .cong a b => ConvClause W R Δ a b
  | .inst P a τ => InstClause W R Δ P a τ
  | .infer _ σ e τ => InferClause W R Δ σ e τ
  | .vtype _ a τ => VTypeClause W R Δ a τ
  | .dom P D => DomClause W R Δ P D
  | _ => True

/-- **The fundamental theorem's skeleton**: once every case of the joint
motive is discharged, every successful execution satisfies its clause. -/
theorem Derives.joint {W : World} {R : Reading V} (hc : DerivesCases W (Form.Joint W R)) {Δ f}
    (h : Derives W Δ f) : f.Joint W R Δ :=
  h.induction hc

end Kernel.Proof.Nbe
