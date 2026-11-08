import Proof.Nbe.Sized
import Proof.Nbe.Realize

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The step-indexed binary logical relation

The semantic argument relates two executions: a left and a right side, each a
world, reading, frame and valuation, together with a typed correspondence that
reads the source rigid variables of open codes as related values, one on each
side, with their shared denotation. A rigid-headed code is read through the
correspondence when it is observed: its head becomes the side's value and its
spine is applied to it. A rigid variable the correspondence does not cover is
related to nothing.

A candidate is the pair of type codes it interprets. `TyOK n K T₀ T₁ X` says
the pair is a type with carrier `X`: sorts at one level; Π codes with a domain
pair of carrier `D`, a mathematical fibre `S` with `X = piV D S`, and, at every
pair of arguments related at the domain, computational fibres (the actual
`InstD` computations) that are types of carrier `S y`; neutral codes through
every pair of weak head reducts, and stuck pairs with one head and related
spines. `El n K T₀ T₁ v₀ v₁ x` relates `v₀` (typed by `T₀`) to `v₁` (typed by
`T₁`) at denotation `x`: both sides denote `x`, are graded and have satisfied
leaves; at a sort, the values are a type pair of carrier `x`; at Π codes, every
pair of related arguments gives related applications at the computational
fibres, in every later compatible pair of worlds; at stuck types, the values
are equal literals or neutrals with one head and related spines. A universe
element is a pair of type codes, so the candidate it represents is the pair
itself: the body of `Π X : Type, X` returns it.

Observations consume index: costs are the sizes of the `DerivesS` derivations
the relation quantifies over, and index `0` keeps only the facts about each
side. Nothing here promises that a computation terminates. -/

universe v

variable {V : Type v} [SetTheory V]

/-- One side of a related pair: its world, reading, frame and valuation. -/
structure Side (V : Type v) where
  W : World
  R : Reading V
  Δ : Ctx
  θ : Valuation V

/-- A pair of sides and the typed correspondence of source rigid variables: a
covered variable reads as one value on each side, of one shared denotation. -/
structure Twin (V : Type v) where
  l : Side V
  r : Side V
  corr : Nat → CVal → Option (CVal × CVal × V)

namespace Side

/-- A computation on this side, with the size of its derivation. -/
def Exec (s : Side V) (f : Form) (c : Nat) : Prop := DerivesS s.W s.Δ f c

/-- What a related value states about one side: it denotes `x`, is graded and
has satisfied leaves. -/
def Base (s : Side V) (v : CVal) (x : V) : Prop :=
  ValDenotes s.W s.R s.Δ s.θ v x ∧ ValGraded s.W s.R s.Δ s.θ v ∧ LeafSat s.W s.R s.Δ s.θ v

/-- A type the side cannot reduce further: no step applies. -/
def Stuck (s : Side V) (T : CVal) : Prop := ∀ T' c, ¬ s.Exec (.step T T') c

end Side

namespace Twin

/-- The pair with its sides exchanged. -/
def swap (K : Twin V) : Twin V where
  l := K.r
  r := K.l
  corr k D := (K.corr k D).map fun e => (e.2.1, e.1, e.2.2)

/-- A later compatible pair: both worlds extend, readings, frames, universe
assignments and locals are unchanged, the correspondence only grows, and the
valuations change only at newly covered variables. -/
structure Le (K K' : Twin V) : Prop where
  wl : WorldExtends K.l.W K'.l.W
  wr : WorldExtends K.r.W K'.r.W
  Rl : K'.l.R = K.l.R
  Rr : K'.r.R = K.r.R
  Δl : K'.l.Δ = K.l.Δ
  Δr : K'.r.Δ = K.r.Δ
  φl : K'.l.θ.φ = K.l.θ.φ
  φr : K'.r.θ.φ = K.r.θ.φ
  locl : K'.l.θ.loc = K.l.θ.loc
  locr : K'.r.θ.loc = K.r.θ.loc
  corr : ∀ k D e, K.corr k D = some e → K'.corr k D = some e
  rigid : ∀ k D, K.corr k D ≠ none → K'.l.θ.rigid k D = K.l.θ.rigid k D ∧
    K'.r.θ.rigid k D = K.r.θ.rigid k D

end Twin

/-- A rigid-headed code. -/
def CVal.RigidHeaded (c : CVal) : Prop := ∃ k D es, c = .neutral (.rigid k D) es

/-- A rigid-headed code's head is covered by the correspondence. -/
def Twin.Covers (K : Twin V) (c : CVal) : Prop :=
  ∀ k D es, c = .neutral (.rigid k D) es → K.corr k D ≠ none

/-- The value a covered rigid-headed code reads as on the left: the left value
of its head applied to its spine. -/
def Twin.ReadL (K : Twin V) (c r : CVal) (cost : Nat) : Prop :=
  ∃ k D es e, c = .neutral (.rigid k D) es ∧ K.corr k D = some e ∧
    K.l.Exec (.applyElims e.1 (es) r) cost

/-- The value a covered rigid-headed code reads as on the right. -/
def Twin.ReadR (K : Twin V) (c r : CVal) (cost : Nat) : Prop :=
  ∃ k D es e, c = .neutral (.rigid k D) es ∧ K.corr k D = some e ∧
    K.r.Exec (.applyElims e.2.1 (es) r) cost

/-- The shapes a pair of type codes may have: two sorts, two Π codes, or a
neutral on one side. -/
def ShapeOK (T₀ T₁ : CVal) : Prop :=
  (∃ u₀ u₁, T₀ = .sort u₀ ∧ T₁ = .sort u₁) ∨ (IsPi T₀ ∧ IsPi T₁) ∨ T₀.IsNeutral ∨ T₁.IsNeutral

mutual

/-- **Related values** `v₀ : T₀` and `v₁ : T₁` at denotation `x`, at index `n`. -/
def El : Nat → Twin V → CVal → CVal → CVal → CVal → V → Prop
  | 0, K, _, _, v₀, v₁, x => K.l.Base v₀ x ∧ K.r.Base v₁ x
  | n + 1, K, T₀, T₁, v₀, v₁, x =>
    K.l.Base v₀ x ∧ K.r.Base v₁ x ∧
    K.Covers T₀ ∧ K.Covers T₁ ∧ K.Covers v₀ ∧ K.Covers v₁ ∧
    -- Covered rigid heads are read through the correspondence.
    (∀ T c, K.ReadL T₀ T c → c ≤ n → El (n - c) K T T₁ v₀ v₁ x) ∧
    (∀ T c, K.ReadR T₁ T c → c ≤ n → El (n - c) K T₀ T v₀ v₁ x) ∧
    (∀ v c, K.ReadL v₀ v c → c ≤ n → El (n - c) K T₀ T₁ v v₁ x) ∧
    (∀ v c, K.ReadR v₁ v c → c ≤ n → El (n - c) K T₀ T₁ v₀ v x) ∧
    (¬ T₀.RigidHeaded → ¬ T₁.RigidHeaded → ¬ v₀.RigidHeaded → ¬ v₁.RigidHeaded →
      ShapeOK T₀ T₁ ∧
      -- A universe relates type pairs of the element's carrier.
      (∀ u₀ u₁, T₀ = .sort u₀ → T₁ = .sort u₁ →
        u₀ K.l.θ.φ = u₁ K.r.θ.φ ∧ x ∈ˢ univ (u₀ K.l.θ.φ) ∧ TyOK (n + 1) K v₀ v₁ x) ∧
      -- Π: related arguments give related applications at the fibres.
      (IsPi T₀ → IsPi T₁ → ∀ K', K.Le K' → ∀ m, m ≤ n → ∀ a₀ a₁ y,
        (∀ D₀ D₁ c₀ c₁, K'.l.Exec (.dom T₀ D₀) c₀ → K'.r.Exec (.dom T₁ D₁) c₁ → c₀ + c₁ ≤ m →
          El (m - (c₀ + c₁)) K' D₀ D₁ a₀ a₁ y) →
        ∀ B₀ B₁ r₀ r₁ c₀ c₁ j₀ j₁, K'.l.Exec (.inst T₀ a₀ B₀) c₀ → K'.r.Exec (.inst T₁ a₁ B₁) c₁ →
          K'.l.Exec (.apply v₀ a₀ r₀) j₀ → K'.r.Exec (.apply v₁ a₁ r₁) j₁ →
          c₀ + c₁ + j₀ + j₁ ≤ m → El (m - (c₀ + c₁ + j₀ + j₁)) K' B₀ B₁ r₀ r₁ (app x y)) ∧
      -- Neutral types: through every pair of weak head reducts.
      (T₀.IsNeutral ∨ T₁.IsNeutral → ∀ P₀ P₁ c₀ c₁, K.l.Exec (.whnf T₀ P₀) c₀ →
        K.r.Exec (.whnf T₁ P₁) c₁ → c₀ + c₁ ≤ n → El (n - (c₀ + c₁)) K P₀ P₁ v₀ v₁ x) ∧
      -- Stuck types: equal literals, or neutrals of one head with related spines.
      (T₀.IsNeutral → T₁.IsNeutral → K.l.Stuck T₀ → K.r.Stuck T₁ →
        (∃ k, v₀ = .nat k ∧ v₁ = .nat k) ∨
        (∃ h₀ es₀ h₁ es₁, v₀ = .neutral h₀ es₀ ∧ v₁ = .neutral h₁ es₁ ∧ SameHead h₀ h₁ ∧
          es₀.length = es₁.length ∧ ∀ (i : Nat) (e₀ e₁ : CElim), es₀[i]? = some e₀ → es₁[i]? = some e₁ →
            (∃ p j, e₀ = .proj p j ∧ e₁ = .proj p j) ∨
            ∃ a₀ a₁, e₀ = .app a₀ ∧ e₁ = .app a₁ ∧
              ∃ m A₀ A₁ y, ∃ _ : m ≤ n, El m K A₀ A₁ a₀ a₁ y)))
  termination_by n _ _ _ _ _ _ => (n, 1)

/-- **A type pair** `T₀`, `T₁` with carrier `X`, at index `n`. -/
def TyOK : Nat → Twin V → CVal → CVal → V → Prop
  | 0, K, T₀, T₁, X => K.l.Base T₀ X ∧ K.r.Base T₁ X
  | n + 1, K, T₀, T₁, X =>
    K.l.Base T₀ X ∧ K.r.Base T₁ X ∧ K.Covers T₀ ∧ K.Covers T₁ ∧
    (∀ T c, K.ReadL T₀ T c → c ≤ n → TyOK (n - c) K T T₁ X) ∧
    (∀ T c, K.ReadR T₁ T c → c ≤ n → TyOK (n - c) K T₀ T X) ∧
    (¬ T₀.RigidHeaded → ¬ T₁.RigidHeaded →
      IsTy X ∧ ShapeOK T₀ T₁ ∧
      (∀ u₀ u₁, T₀ = .sort u₀ → T₁ = .sort u₁ → u₀ K.l.θ.φ = u₁ K.r.θ.φ) ∧
      (IsPi T₀ → IsPi T₁ → ∃ D S, X = piV D S ∧
        (∀ D₀ D₁ c₀ c₁, K.l.Exec (.dom T₀ D₀) c₀ → K.r.Exec (.dom T₁ D₁) c₁ → c₀ + c₁ ≤ n →
          TyOK (n - (c₀ + c₁)) K D₀ D₁ D) ∧
        ∀ K', K.Le K' → ∀ m, m ≤ n → ∀ a₀ a₁ y,
          (∀ D₀ D₁ c₀ c₁, K'.l.Exec (.dom T₀ D₀) c₀ → K'.r.Exec (.dom T₁ D₁) c₁ → c₀ + c₁ ≤ m →
            El (m - (c₀ + c₁)) K' D₀ D₁ a₀ a₁ y) →
          ∀ B₀ B₁ c₀ c₁, K'.l.Exec (.inst T₀ a₀ B₀) c₀ → K'.r.Exec (.inst T₁ a₁ B₁) c₁ →
            c₀ + c₁ ≤ m → TyOK (m - (c₀ + c₁)) K' B₀ B₁ (S y)) ∧
      (T₀.IsNeutral ∨ T₁.IsNeutral → ∀ P₀ P₁ c₀ c₁, K.l.Exec (.whnf T₀ P₀) c₀ →
        K.r.Exec (.whnf T₁ P₁) c₁ → c₀ + c₁ ≤ n → TyOK (n - (c₀ + c₁)) K P₀ P₁ X) ∧
      (T₀.IsNeutral → T₁.IsNeutral → K.l.Stuck T₀ → K.r.Stuck T₁ →
        ∃ h₀ es₀ h₁ es₁, T₀ = .neutral h₀ es₀ ∧ T₁ = .neutral h₁ es₁ ∧ SameHead h₀ h₁ ∧
          es₀.length = es₁.length ∧ ∀ (i : Nat) (e₀ e₁ : CElim), es₀[i]? = some e₀ → es₁[i]? = some e₁ →
            (∃ p j, e₀ = .proj p j ∧ e₁ = .proj p j) ∨
            ∃ a₀ a₁, e₀ = .app a₀ ∧ e₁ = .app a₁ ∧
              ∃ m A₀ A₁ y, ∃ _ : m ≤ n, El m K A₀ A₁ a₀ a₁ y))
  termination_by n _ _ _ _ => (n, 0)

end

/-- **Related computations**: every pair of executions within the index gives
related results at the remaining index. -/
def Comp (n : Nat) (K : Twin V) (T₀ T₁ : CVal) (q₀ q₁ : CVal → Form) (x : V) : Prop :=
  ∀ v₀ v₁ c₀ c₁, K.l.Exec (q₀ v₀) c₀ → K.r.Exec (q₁ v₁) c₁ → c₀ + c₁ ≤ n →
    El (n - (c₀ + c₁)) K T₀ T₁ v₀ v₁ x

end Kernel.Proof.Nbe
