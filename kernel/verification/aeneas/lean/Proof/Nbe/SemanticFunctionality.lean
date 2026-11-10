import Proof.Nbe.Realize
import Proof.Nbe.SemanticStorage

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! `ValDenotes` does not determine one value for an arbitrary code. A
closure's captured-cell premise constrains present cells only. A missing
referenced cell can therefore receive different values in the existential
assignment used by the closure's denotation rule. Typed execution must supply
the chosen interpretation rather than infer uniqueness from the bare code.
Rigid and local heads read the fixed valuation, and `unused` has no rule.
The closure rules choose a captured assignment, the lambda-type rule uses
realization, and spine rules operate on the denotations their premises choose;
none imposes a general uniqueness condition on the underlying value codes. -/

universe v
variable {V : Type v} [SetTheory V]

/-- The unused-cell marker has no denotation rule. -/
theorem ValDenotes.unused_false {W : World} {R : Reading V} {Δ θ X}
    (h : ValDenotes W R Δ θ .unused X) : False := by cases h

namespace MissingCapture

/-- One stored de Bruijn variable, with no constant or universe dependencies. -/
noncomputable def reading : Reading V where
  t := Storage.terms [.Bound 0#u32] [] (by decide +kernel) (by decide +kernel)
  env := Storage.environment
  image := Env.empty
  cval _ _ := pt
  locals _ := none

/-- The empty captured environment leaves the referenced cell unconstrained. -/
def captured : CEnv := .mk id []

/-- Its domain reads the missing cell; its body is the newly bound variable. -/
def closure : CVal := .lam 0#u32 captured 0#u32

theorem variable_read : Spec.ExprReads (reading (V := V)).t (reading (V := V)).env
    (reading (V := V)).locals 0#u32 (.bvar 0) := by
  apply Spec.ExprReads.bound (j := 0#u32)
  simp only [reading, Storage.terms_nodes]
  rfl

/-- Every choice of the missing cell yields a denotation of the same code
under the same external valuation. -/
theorem denotes {W : World} {Δ : Ctx} {θ : Valuation V} (A : V) :
    ValDenotes W reading Δ θ closure (lamV A id) := by
  apply Sem.lam (ρ := fun _ => A)
  · intro i a _ h
    simp [captured, CEnv.cell, CEnv.cells] at h
  · exact ⟨_, variable_read, .bvar⟩
  · intro x _
    exact ⟨_, variable_read, .bvar⟩

/-- The empty-domain interpretation is the proof point. -/
theorem denotes_point {W : World} {Δ : Ctx} {θ : Valuation V} :
    ValDenotes W reading Δ θ closure (pt : V) := by
  have emptyEq : lamV (empty : V) id = pt := lamV_of_empty fun x => not_mem_empty x
  exact emptyEq ▸ denotes (W := W) (Δ := Δ) (θ := θ) (empty : V)

/-- The natural-number-domain interpretation is a graph and differs from
the proof point, because its value at zero is zero. -/
theorem natural_identity_ne_point : lamV (omega : V) id ≠ pt :=
  lamV_ne_pt_of empty_mem_omega (Ne.symm pt_ne_empty)

/-- The closure is graded using the natural-number-domain interpretation.
Grading chooses a captured assignment and does not constrain the other
assignments admitted by the denotation rule. -/
theorem graded {W : World} {Δ : Ctx} {θ : Valuation V} :
    ValGraded W reading Δ θ closure := by
  apply Sem.gLam (ρ := fun _ => omega)
  · intro i a _ h
    simp [captured, CEnv.cell, CEnv.cells] at h
  · intro i a _ h
    simp [captured, CEnv.cell, CEnv.cells] at h
  · exact ⟨_, variable_read, .bvar⟩
  · intro D hD
    have fixed : D = (omega : V) := TermDen.functional hD ⟨_, variable_read, .bvar⟩
    subst D
    refine ⟨IsTy_omega, fun x _ => ⟨_, variable_read, .bvar⟩, fun _ => omega, ?_, fun _ _ => IsTy_omega⟩
    intro x hx y hy
    have fixed : y = x := TermDen.functional hy ⟨_, variable_read, .bvar⟩
    exact fixed ▸ hx

end MissingCapture

/-- Value denotation is not functional on arbitrary codes: the same closure
at one fixed world, frame and external valuation denotes both the proof point
and a distinct graph. No statement about `unused`, rigid variables, locals or
well-scoped typed executions is required for this counterexample. -/
theorem ValDenotes.not_functional (W : World) (Δ : Ctx) (θ : Valuation V) :
    ¬ ∀ a X Y, ValDenotes W MissingCapture.reading Δ θ a X →
      ValDenotes W MissingCapture.reading Δ θ a Y → X = Y := by
  intro unique
  have equal := unique MissingCapture.closure pt (lamV (omega : V) id)
    MissingCapture.denotes_point (MissingCapture.denotes omega)
  exact MissingCapture.natural_identity_ne_point equal.symm

/-- Structural grading does not restore functionality of arbitrary codes. -/
theorem ValDenotes.not_functional_even_graded (W : World) (Δ : Ctx) (θ : Valuation V) :
    ∃ a X Y, ValGraded W MissingCapture.reading Δ θ a ∧
      ValDenotes W MissingCapture.reading Δ θ a X ∧
      ValDenotes W MissingCapture.reading Δ θ a Y ∧ X ≠ Y := by
  exact ⟨MissingCapture.closure, pt, lamV (omega : V) id, MissingCapture.graded,
    MissingCapture.denotes_point, MissingCapture.denotes omega,
    Ne.symm MissingCapture.natural_identity_ne_point⟩

end Kernel.Proof.Nbe
