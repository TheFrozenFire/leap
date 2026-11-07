import Proof.Nbe.Judgments

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe v

/-- The meanings a semantic world assigns: constants at universe values, the
denotation of a stored term under a universe assignment, bound values and
local values, structure projections, literals, and con-leche's
well-denotedness of a value. -/
structure Model (V : Type v) where
  const : Std.U32 → List Nat → V
  term : Assign → (Nat → V) → (Nat → V) → Std.U32 → V → Prop
  proj : Std.U32 → Nat → V → V
  nat : Nat → V
  str : Std.U32 → V
  graded : V → Prop

variable {V : Type v} [SetTheory V]

/-- A semantic valuation: universe parameters, rigid variables by depth and
type, and the store's locals. -/
structure Valuation (V : Type v) where
  φ : Assign
  rigid : Nat → CVal → V
  loc : Nat → V

open Classical in
/-- The valuation sending the rigid variable of depth `k` and type `d` to `x`. -/
noncomputable def Valuation.bind (θ : Valuation V) (k : Nat) (d : CVal) (x : V) : Valuation V :=
  { θ with rigid := fun k' d' => if k' = k ∧ d' = d then x else θ.rigid k' d' }

/-- The values of a frame's term-level locals. -/
noncomputable def Valuation.free (θ : Valuation V) (Δ : Ctx) (i : Nat) : V :=
  match Δ.locals i with
  | some l => θ.loc l.id
  | none => pt

/-- Semantic judgments: a value's denotation, and a type's realization as a
representation-sensitive type view. -/
inductive SForm (V : Type v) where
  | val (Δ : Ctx) (θ : Valuation V) (a : CVal) (x : V)
  | realizes (Δ : Ctx) (θ : Valuation V) (τ : CVal) (T : TypeShape CVal V)

/-- A closure's captured cells denote the corresponding values of `ρ`. -/
def CellsDenote (P : CVal → V → Prop) (σ : CEnv) (ρ : Nat → V) : Prop :=
  ∀ i a, σ.cell i = some a → P a (ρ i)

/-- Denotation follows a value's structure, its captured environment and its
body term's meaning; it never runs the evaluator. Realization is
constructor-directed: a Π evaluates its body under a fresh variable, a
lambda's type infers its body there, and that open code is fixed before the
fresh variable's value varies. -/
inductive Sem (W : World) (M : Model V) : SForm V → Prop
  | rigid {Δ θ k ty} : Sem W M (.val Δ θ (.neutral (.rigid k ty) []) (θ.rigid k ty))
  | loc {Δ θ id i ty val} : Sem W M (.val Δ θ (.neutral (.loc id i ty val) []) (θ.loc id))
  | const {Δ θ n us c} :
      Sem W M (.val Δ θ (.neutral (.const n us c) []) (M.const n (us.map (· θ.φ))))
  | spineApp {Δ θ h es a F A} : Sem W M (.val Δ θ (.neutral h es) F) → Sem W M (.val Δ θ a A) →
      Sem W M (.val Δ θ (.neutral h (es ++ [.app a])) (app F A))
  | spineProj {Δ θ h es n i S} : Sem W M (.val Δ θ (.neutral h es) S) →
      Sem W M (.val Δ θ (.neutral h (es ++ [.proj n i])) (M.proj n i S))
  | lam {Δ θ d σ b ρ D F} : (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      M.term (σ.subst θ.φ) ρ (θ.free Δ) d D →
      (∀ x, x ∈ˢ D → M.term (σ.subst θ.φ) (push x ρ) (θ.free Δ) b (F x)) →
      Sem W M (.val Δ θ (.lam d σ b) (lamV D F))
  | pi {Δ θ d σ b ρ D B} : (∀ i a, σ.cell i = some a → Sem W M (.val Δ θ a (ρ i))) →
      M.term (σ.subst θ.φ) ρ (θ.free Δ) d D →
      (∀ x, x ∈ˢ D → M.term (σ.subst θ.φ) (push x ρ) (θ.free Δ) b (B x)) →
      Sem W M (.val Δ θ (.pi d σ b) (piV D B))
  | lamType {Δ θ d σ b T} : Sem W M (.realizes Δ θ (.lamType d σ b) T) →
      Sem W M (.val Δ θ (.lamType d σ b) T.meaning)
  | sort {Δ θ u} : Sem W M (.val Δ θ (.sort u) (univ (u θ.φ)))
  | nat {Δ θ n} : Sem W M (.val Δ θ (.nat n) (M.nat n))
  | str {Δ θ e} : Sem W M (.val Δ θ (.str e) (M.str e))
  | rSort {Δ θ u} : Sem W M (.realizes Δ θ (.sort u) (.atom (univ (u θ.φ))))
  | rNeutral {Δ θ h es X} : Sem W M (.val Δ θ (.neutral h es) X) →
      Sem W M (.realizes Δ θ (.neutral h es) (.atom X))
  | rPi {Δ θ d σ b dc D β B} : EvalD W Δ σ d dc → Sem W M (.realizes Δ θ dc D) →
      EvalD W Δ.under (σ.push (Δ.fresh dc)) b β →
      (∀ x, x ∈ˢ D.meaning → Sem W M (.realizes Δ.under (θ.bind Δ.depth dc x) β (B x))) →
      Sem W M (.realizes Δ θ (.pi d σ b) (.pi (.pi d σ b) D.meaning B))
  | rLamType {Δ θ d σ b D β B} : Sem W M (.realizes Δ θ d D) →
      InferD W Δ.under .io (σ.push (Δ.fresh d)) b β →
      (∀ x, x ∈ˢ D.meaning → Sem W M (.realizes Δ.under (θ.bind Δ.depth d x) β (B x))) →
      Sem W M (.realizes Δ θ (.lamType d σ b) (.pi (.lamType d σ b) D.meaning B))

/-- Value `a` denotes `x`. -/
abbrev ValDenotes (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (a : CVal) (x : V) :
    Prop := Sem W M (.val Δ θ a x)

/-- Type code `τ` realizes the type view `T`. -/
abbrev TypeRealizes (W : World) (Δ : Ctx) (M : Model V) (θ : Valuation V) (τ : CVal)
    (T : TypeShape CVal V) : Prop := Sem W M (.realizes Δ θ τ T)

/-- A value is a neutral: the stronger infer-only clause applies to it. -/
def CVal.IsNeutral : CVal → Prop
  | .neutral .. => True
  | _ => False

/-- The typing evidence of a captured value: its own derived type (not a
binder annotation, nor any type containing its denotation), that type's
realization, the value's denotation and grading, and the infer-only claim. -/
structure CaptureCert (W : World) (Δ : Ctx) (M : Model V) (θ : Valuation V) (a : CVal) where
  type : CVal
  shape : TypeShape CVal V
  meaning : V
  typing : VTypeD W Δ .io a type
  realizes : TypeRealizes W Δ M θ type shape
  denotes : ValDenotes W M Δ θ a meaning
  graded : M.graded meaning
  claim : IORelN a.IsNeutral shape meaning

/-- The captured cells a computation demands carry typing evidence; a
full-grade capture is moreover a member of its type. Cells nothing demands,
such as `Unused`, need none. -/
def EnvSat (W : World) (M : Model V) (Δ : Ctx) (θ : Valuation V) (g : Grade) (σ : CEnv)
    (demand : Nat → Prop) : Prop :=
  ∀ i a, demand i → σ.cell i = some a →
    ∃ c : CaptureCert W Δ M θ a, g = .full → IOMem c.shape c.meaning

end Kernel.Proof.Nbe
