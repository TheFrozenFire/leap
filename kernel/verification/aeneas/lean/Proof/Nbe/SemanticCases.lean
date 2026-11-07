import Proof.Nbe.SemanticSpec
import Proof.Nbe.Milestone

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Acceptance cases of the semantic theorems

The rigid-head case of `VTypeSound`, at both grades, and the ordinary-Π
instantiation of `∀ A : Type, A` at a Π-shaped type: the structural agreement
of type views the previous statement concluded fails there, and the semantic
equality `InstSound` concludes holds. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A rigid variable with an empty spine denotes its valuation's value. -/
theorem ValDenotes.rigid_inv {W : World} {M : Model V} {Δ θ k ty x}
    (h : ValDenotes W M Δ θ (.neutral (.rigid k ty) []) x) : x = θ.rigid k ty := by
  generalize ha : (CVal.neutral (.rigid k ty) [] : CVal) = a at h
  cases h with
  | rigid => cases ha; rfl
  | loc => cases ha
  | const => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

/-- **The rigid-head case of `VTypeSound`.** A rigid variable's derived type is
its recorded type; its value is a member of every view that type realizes by
leaf satisfaction, so it is graded and satisfies the membership and infer-only
clauses, at either grade. -/
theorem vtypeSound_rigid {W : World} {M : Model V} {g : Grade} {Δ θ k ty τ x T}
    (hleaf : LeafSat W M Δ θ (.neutral (.rigid k ty) []))
    (ht : VTypeD W Δ g (.neutral (.rigid k ty) []) τ)
    (hx : ValDenotes W M Δ θ (.neutral (.rigid k ty) []) x) (hT : TypeRealizes W Δ M θ τ T) :
    (g = .full → ValGraded W M Δ θ (.neutral (.rigid k ty) []) ∧ IOMem T x) ∧
      IORelN (CVal.neutral (.rigid k ty) []).IsNeutral T x := by
  rw [vtype_rigid_inv ht] at hT
  rw [hx.rigid_inv]
  have hm : IOMem T (θ.rigid k ty) := hleaf.head T hT
  exact ⟨fun _ => ⟨.gHead, hm⟩, IORelN.of_mem hm⟩

/-- `VTypeSound` holds on every rigid variable, at either grade. -/
theorem vtypeSound_rigid_case (W : World) (M : Model V) (g : Grade) :
    ∀ Δ θ k ty τ x T, SemWorld W M → FrameSat W M Δ θ →
      LeafSat W M Δ θ (.neutral (.rigid k ty) []) → VTypeD W Δ g (.neutral (.rigid k ty) []) τ →
      ValDenotes W M Δ θ (.neutral (.rigid k ty) []) x →
      (g = .io → ValGraded W M Δ θ (.neutral (.rigid k ty) [])) → TypeRealizes W Δ M θ τ T →
      (g = .full → ValGraded W M Δ θ (.neutral (.rigid k ty) []) ∧ IOMem T x) ∧
        IORelN (CVal.neutral (.rigid k ty) []).IsNeutral T x :=
  fun _ _ _ _ _ _ _ _ _ hl ht hx _ hT => vtypeSound_rigid hl ht hx hT

/-! ## Instantiating `∀ A : Type, A` at a Π type -/

namespace InstCounterexample

/-- `Type` at term 0 and the bound variable at term 1. -/
def world : World where
  node e := if e = 0#u32 then some (.Sort 0#u32) else if e = 1#u32 then some (.Bound 0#u32) else none
  level j := if j = 0#u32 then some fun _ => 1 else none
  decl _ := none
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False

def root : CEnv := .mk id []

/-- `∀ A : Type, A`. -/
def piAll : CVal := .pi 0#u32 root 1#u32

/-- `Type → Type`, a Π-shaped argument. -/
def arg : CVal := .pi 0#u32 root 0#u32

theorem sort_node : world.node 0#u32 = some (.Sort 0#u32) := by simp [world]
theorem bound_node : world.node 1#u32 = some (.Bound 0#u32) := by simp [world]
theorem type_level : world.level 0#u32 = some fun _ => 1 := by simp [world]

/-- Evaluating `Type` gives the sort of level one. -/
theorem eval_sort {Δ σ v} (h : EvalD world Δ σ 0#u32 v) : v = .sort fun _ => 1 := by
  cases h with
  | sort hn hl hv =>
    simp [world] at hn
    subst hn
    simp [world] at hl
    subst hl
    rw [hv]; rfl
  | _ => simp_all [world]

/-- Evaluating the bound variable gives the innermost cell. -/
theorem eval_bound {Δ σ v} (h : EvalD world Δ σ 1#u32 v) : σ.cell 0 = some v := by
  cases h with
  | bound hn hc =>
    simp [world] at hn
    subst hn
    simpa using hc
  | _ => simp_all [world]

/-- The instantiation is the argument itself. -/
theorem inst_arg (Δ : Ctx) : InstD world Δ piAll arg arg :=
  .instPi (.bound bound_node rfl)

/-- A Π code realizes only Π views. -/
theorem realizes_pi_shape {M : Model V} {Δ θ d σ b T}
    (h : TypeRealizes world Δ M θ (.pi d σ b) T) : ∃ code A B', T = .pi code A B' := by
  cases h with
  | rPi => exact ⟨_, _, _, rfl⟩

/-- A neutral code realizes only atoms. -/
theorem realizes_neutral_atom {M : Model V} {Δ θ h es T}
    (hr : TypeRealizes world Δ M θ (.neutral h es) T) : ∃ X, T = .atom X ∧ ValDenotes world M Δ θ (.neutral h es) X := by
  cases hr with
  | rNeutral hX => exact ⟨_, rfl, hX⟩

/-- The fibre of `∀ A : Type, A` at every argument is an atom: its body
evaluates to the fresh variable. -/
theorem fibre_atom {M : Model V} {Δ θ code D B}
    (hp : TypeRealizes world Δ M θ piAll (.pi code D B)) :
    ∀ x, x ∈ˢ D → B x = .atom x := by
  cases hp with
  | @rPi _ _ _ _ _ dc D0 k β _ hd _ _ _ hβ hB =>
    intro x hx
    have hcell := eval_bound hβ
    simp only [CEnv.cell_push_zero, Option.some.injEq] at hcell
    subst hcell
    obtain ⟨X, hX, hden⟩ := realizes_neutral_atom (hB x hx)
    rw [hX, show X = x from by
      rw [ValDenotes.rigid_inv hden]; simp [Valuation.bind]]

/-- **The previous `InstSound` conclusion fails.** Instantiating
`∀ A : Type, A` at `Type → Type` returns a Π-shaped type, whose every view is a
Π, while the generic fibre's view is an atom; no structural agreement relates
them. -/
theorem inst_views_differ (M : Model V) (Δ : Ctx) (θ : Valuation V) {code D B T}
    (hp : TypeRealizes world Δ M θ piAll (.pi code D B)) (hT : TypeRealizes world Δ M θ arg T) :
    InstD world Δ piAll arg arg ∧ ∀ x, x ∈ˢ D → ¬ T.Equivalent (B x) := by
  refine ⟨inst_arg Δ, fun x hx he => ?_⟩
  have hB := fibre_atom hp
  obtain ⟨c, A, B', rfl⟩ := realizes_pi_shape hT
  rw [hB x hx] at he
  cases he

/-- The universe `Type` is what both the term and the code of `Type` mean. -/
theorem sort_realizes {M : Model V} {Δ θ T}
    (h : TypeRealizes world Δ M θ (.sort fun _ => 1) T) : T = .atom (univ 1) := by
  cases h with
  | rSort => rfl

theorem termDen_sort {M : Model V} {φ loc ρ y} (h : TermDen world M φ loc ρ 0#u32 y) :
    y = univ 1 := by
  cases h with
  | sort hn hl =>
    simp [world] at hn
    subst hn
    simp [world] at hl
    subst hl
    rfl
  | _ => simp_all [world]

/-- The meaning of `Type → Type` as a type view. -/
theorem arg_meaning {M : Model V} {Δ θ T} (hT : TypeRealizes world Δ M θ arg T) :
    T.meaning = piV (univ 1) fun _ => univ 1 := by
  cases hT with
  | @rPi _ _ _ _ _ dc D k β B hd hD _ _ hβ hB =>
    rw [eval_sort hd] at hD
    have hDe := sort_realizes hD
    subst hDe
    rw [eval_sort hβ] at hB
    simp only [TypeShape.meaning] at hB ⊢
    exact piV_congr fun y hy => by rw [sort_realizes (hB y hy)]; rfl

/-- The denotation of `Type → Type`. -/
theorem arg_denotes {M : Model V} {Δ θ x} (hx : ValDenotes world M Δ θ arg x) :
    x = piV (univ 1) fun _ => univ 1 := by
  cases hx with
  | @pi _ _ _ _ _ ρ D B _ hd hb =>
    obtain rfl := termDen_sort hd
    exact piV_congr fun y hy => termDen_sort (hb y hy)

/-- **The restated `InstSound` conclusion holds** on this instantiation: the
instantiated type's view means the generic fibre's at the argument's
denotation, in every model. -/
theorem inst_meaning_agrees (M : Model V) (Δ : Ctx) (θ : Valuation V) {code D B T x}
    (hp : TypeRealizes world Δ M θ piAll (.pi code D B)) (hx : ValDenotes world M Δ θ arg x)
    (hxD : x ∈ˢ D) (hT : TypeRealizes world Δ M θ arg T) : T.meaning = (B x).meaning := by
  have hB := fibre_atom hp
  rw [hB x hxD, arg_meaning hT, arg_denotes hx]
  rfl

end InstCounterexample

end Kernel.Proof.Nbe
