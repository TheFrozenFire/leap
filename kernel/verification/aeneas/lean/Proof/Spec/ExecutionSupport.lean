import Proof.Spec.CleanDerivation
import Proof.Nbe.KeyEnvironmentSupportBE

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- Support of a semantic subject includes the support of every structural child. -/
theorem Supported.child {parent child : Subject}
    (supported : Supported R allowed parent) (member : child ∈ subjectChildren parent) :
    Supported R allowed child := fun _ used => supported _ (.child member used)

/-- Every captured cell is one of its environment's structural children. -/
private theorem capture_child_of_cell {σ : CEnv} {i value}
    (captured : σ.cell i = some value) :
    Subject.value value ∈ subjectChildren (.capture σ) := by
  cases σ with
  | mk assignment cells =>
    have indexed : cells[i]? = some (some value) := Option.join_eq_some_iff.mp captured
    exact List.mem_flatMap.mpr ⟨some value, List.mem_of_getElem? indexed, by simp⟩

/-- Captured-environment support is precisely support of all occupied cells. -/
theorem Supported.capture_iff {σ : CEnv} :
    Supported R allowed (.capture σ) ↔
      ∀ i value, σ.cell i = some value → Supported R allowed (.value value) := by
  constructor
  · intro supported i value captured
    exact supported.child (capture_child_of_cell captured)
  · intro cells n used
    cases used with
    | child member used =>
      cases σ with
      | mk assignment captured =>
        change _ ∈ captured.flatMap (fun cell => cell.toList.map Subject.value) at member
        obtain ⟨cell, cellMember, child⟩ := List.mem_flatMap.mp member
        cases cell with
        | none => simp at child
        | some value =>
          simp only [Option.toList_some, List.map_cons, List.map_nil,
            List.mem_singleton] at child
          cases child
          obtain ⟨i, indexed⟩ := List.mem_iff_getElem?.mp cellMember
          exact cells i value (Option.join_eq_some_iff.mpr indexed) n used

/-- Exact capture restriction preserves constant support of every occupied
cell, including captures unmentioned by the term being normalized. -/
theorem Supported.capture_restricts {σ τ : CEnv}
    (supported : Supported R allowed (.capture σ)) (restriction : τ.Restricts σ) :
    Supported R allowed (.capture τ) :=
  Supported.capture_iff.mpr fun i value captured =>
    Supported.capture_iff.mp supported i value (restriction.2 i value captured)

/-- Cell-free declaration roots have no structural constant support. -/
theorem supported_root (assignment : Assign → Assign) :
    Supported R allowed (.capture (.mk assignment [])) := by
  refine (Supported.capture_iff (R := R) (allowed := allowed)
    (σ := .mk assignment [])).mpr ?_
  intro i value captured
  simp [CEnv.cell, CEnv.cells] at captured

/-- Entering a binder or let preserves capture support when its new value is
supported. No property of unused source cells is discarded. -/
theorem Supported.capture_push {σ : CEnv} {value : CVal}
    (supported : Supported R allowed (.capture σ))
    (newValue : Supported R allowed (.value value)) :
    Supported R allowed (.capture (σ.push value)) := by
  refine (Supported.capture_iff (R := R) (allowed := allowed)
    (σ := σ.push value)).mpr ?_
  intro i old captured
  cases i with
  | zero =>
    have same := Option.some.inj captured
    exact same ▸ newValue
  | succ i => exact Supported.capture_iff.mp supported i old captured

/-- An exact source reading transfers expression support to its arena handle. -/
theorem supported_term_of_reading {handle expression}
    (reading : Spec.ExprReads R.t R.env R.locals handle expression)
    (supported : ∀ n, Spec.ExprUses expression n → allowed n) :
    Supported R allowed (.term handle) := by
  intro n used
  cases used with
  | term other use => exact supported n (reading.functional other ▸ use)
  | child member _ => cases member

/-- Values have only their listed structural children as constant support. -/
theorem supported_value {value : CVal}
    (children : ∀ child ∈ subjectChildren (.value value), Supported R allowed child) :
    Supported R allowed (.value value) := by
  intro n used
  cases used with
  | child member used => exact children _ member n used

/-- Heads have only their listed structural children as constant support. -/
theorem supported_head {head : CHead}
    (children : ∀ child ∈ subjectChildren (.head head), Supported R allowed child) :
    Supported R allowed (.head head) := by
  intro n used
  cases used with
  | child member used => exact children _ member n used

/-- Judgment support is support of each of its inputs and outputs. -/
theorem supported_form {form : Form}
    (children : ∀ child ∈ formSubjects form, Supported R allowed child) :
    Supported R allowed (.form form) := by
  intro n used
  cases used with
  | child member used => exact children _ member n used

/-- Evaluation's complete structural support includes its captured cells,
source source syntax and result. -/
theorem supported_eval {σ e value}
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e))
    (result : Supported R allowed (.value value)) :
    Supported R allowed (.form (.eval σ e value)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.append_assoc, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rfl | rfl <;> assumption

/-- A readable lambda exposes the support of both stored subterms. -/
theorem supported_lam_terms {W : World} (matching : ReadingMatches W R) {e d b E}
    (node : W.node e = some (.Lam d b))
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (sourceSupport : Supported R allowed (.term e)) :
    Supported R allowed (.term d) ∧ Supported R allowed (.term b) := by
  rw [matching.nodes] at node
  cases reading with
  | lam indexed domain body =>
    cases node.symm.trans indexed
    exact ⟨supported_term_of_reading domain fun n use => sourceSupport n (.term (.lam indexed domain body) (.lamType use)),
      supported_term_of_reading body fun n use => sourceSupport n (.term (.lam indexed domain body) (.lamBody use))⟩
  | _ => simp_all

/-- A readable dependent function type exposes both stored subterms. -/
theorem supported_pi_terms {W : World} (matching : ReadingMatches W R) {e d b E}
    (node : W.node e = some (.Pi d b))
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (sourceSupport : Supported R allowed (.term e)) :
    Supported R allowed (.term d) ∧ Supported R allowed (.term b) := by
  rw [matching.nodes] at node
  cases reading with
  | pi indexed domain body =>
    cases node.symm.trans indexed
    exact ⟨supported_term_of_reading domain fun n use => sourceSupport n (.term (.pi indexed domain body) (.piType use)),
      supported_term_of_reading body fun n use => sourceSupport n (.term (.pi indexed domain body) (.piBody use))⟩
  | _ => simp_all

/-- Lambda capture pruning preserves dependency-scoped evaluation. -/
theorem scoped_lam_of_restriction {W : World} (matching : ReadingMatches W R)
    {Δ σ τ e d b E} (node : W.node e = some (.Lam d b))
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (frame : Supported R allowed (.frame Δ))
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e))
    (restriction : τ.Restricts σ) (agreement : Agree W e σ τ) :
    ScopedDerives W R allowed Δ (.eval σ e (.lam d τ b)) := by
  obtain ⟨domain, body⟩ := supported_lam_terms matching node reading sourceSupport
  apply ScopedDerives.lam node agreement frame
  apply supported_eval capture sourceSupport
  apply supported_value
  intro child member
  simp only [subjectChildren, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact domain
  · exact capture.capture_restricts restriction
  · exact body

/-- Pi capture pruning preserves dependency-scoped evaluation. -/
theorem scoped_pi_of_restriction {W : World} (matching : ReadingMatches W R)
    {Δ σ τ e d b E} (node : W.node e = some (.Pi d b))
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (frame : Supported R allowed (.frame Δ))
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e))
    (restriction : τ.Restricts σ) (agreement : Agree W e σ τ) :
    ScopedDerives W R allowed Δ (.eval σ e (.pi d τ b)) := by
  obtain ⟨domain, body⟩ := supported_pi_terms matching node reading sourceSupport
  apply ScopedDerives.pi node agreement frame
  apply supported_eval capture sourceSupport
  apply supported_value
  intro child member
  simp only [subjectChildren, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact domain
  · exact capture.capture_restricts restriction
  · exact body

/-- Actual generated key normalization preserves all captured constants on
the same output ghost that satisfies the evaluator invariant. -/
theorem keyEnv_execution_support {W G Δ names self env σ e out}
    (invariant : Inv W G Δ names self)
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (supported : Supported R allowed (.capture σ))
    (call : nbe.Engine.key_env self env e = ok out) :
    EnginePost W names G Δ self out (fun _ G' Rd key =>
      ∃ τ, EnvRep Rd key τ ∧ Supported R allowed (.capture τ) ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
  obtain ⟨G', Δ', ghost, frame, valid, growth, post⟩ :=
    keyEnv_execution_restricts invariant source below usable call
  refine ⟨G', Δ', ghost, frame, valid, growth, fun key success => ?_⟩
  obtain ⟨τ, reading, restriction, origin, agreement⟩ := post key success
  exact ⟨τ, reading, supported.capture_restricts restriction, origin, agreement⟩

end Kernel.Proof.ModelConstruction
