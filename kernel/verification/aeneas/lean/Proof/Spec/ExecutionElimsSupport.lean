import Proof.Spec.ExecutionMany
import Proof.Spec.ExecutionProjection
import Proof.Nbe.ElimsBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

/-- Elimination support retains the input, every elimination and the result. -/
theorem supported_elims_parts {fn eliminations result}
    (support : Supported source allowed (.form (.applyElims fn eliminations result))) :
    Supported source allowed (.value fn) ∧
      (∀ elimination ∈ eliminations, Supported source allowed (.elim elimination)) ∧
      Supported source allowed (.value result) := by
  refine ⟨support.child (by simp [subjectChildren, formSubjects]), ?_,
    support.child (by simp [subjectChildren, formSubjects])⟩
  intro elimination member
  exact support.child (by simp [subjectChildren, formSubjects, member])

private theorem appended_elims_support {W frame fn eliminations applied rest result}
    (initial : ScopedDerives W source allowed frame (.applyElims fn eliminations applied))
    (tail : ScopedDerives W source allowed frame (.applyElims applied rest result)) :
    Supported source allowed (.form (.applyElims fn (eliminations ++ rest) result)) := by
  obtain ⟨fnSupport, prefixSupport, _⟩ := supported_elims_parts initial.formSupport
  obtain ⟨_, restSupport, resultSupport⟩ := supported_elims_parts tail.formSupport
  apply supported_apply_elims fnSupport _ resultSupport
  intro elimination member
  rcases List.mem_append.mp member with first | last
  · exact prefixSupport elimination first
  · exact restSupport elimination last

/-- Scoped elimination derivations compose on their original intermediate
value, retaining all the discarded arguments and projection owners. -/
theorem ScopedDerives.applyElims_append {W frame fn eliminations applied rest result}
    (initial : ScopedDerives W source allowed frame (.applyElims fn eliminations applied))
    (tail : ScopedDerives W source allowed frame (.applyElims applied rest result)) :
    ScopedDerives W source allowed frame (.applyElims fn (eliminations ++ rest) result) := by
  induction eliminations generalizing fn with
  | nil => cases initial; exact tail
  | cons elimination eliminations ih =>
    have support := appended_elims_support initial tail
    cases elimination with
    | app argument => cases initial with
      | elimsApp checked more _ _ =>
        exact .elimsApp checked (ih more) tail.frameSupport support
    | proj owner index => cases initial with
      | elimsProjRed reducible reduced projected more _ _ =>
        exact .elimsProjRed reducible reduced projected (ih more) tail.frameSupport support
      | elimsProj stuck projected more _ _ =>
        exact .elimsProj stuck projected (ih more) tail.frameSupport support

/-- Mixed-elimination provenance has a support transformer at every replay
root, on the ordinary operation's exact input and output codes. -/
def DependencyElimsEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (fn : CVal) (eliminations : List CElim) (frame : Ctx) (result : CVal) : Prop :=
  Derives W frame (.applyElims fn eliminations result) ∧ ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame frame) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value fn) →
    (∀ elimination ∈ eliminations, Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.elim elimination)) →
    DependencyDerives history root W source frame (.applyElims fn eliminations result)

/-- Mixed-spine evidence replays after local growth at a supported frame. -/
theorem dependency_elims_atOrigin_grow {history W ghost later origin frame fn eliminations result}
    (evidence : AtOrigin ghost origin frame
      (fun replay => DependencyElimsEvidence history W source fn eliminations replay result))
    (growth : LocalTable.Grows ghost.locals later.locals) :
    AtOrigin later origin frame
      (fun replay => DependencyElimsEvidence history W source fn eliminations replay result) := by
  intro replay current permitted parameters scope
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  obtain ⟨ordinary, checked⟩ := evidence (replay.restrictTo ghost.locals) rfl
    (by cases origin <;> exact permitted) parameters scope
  refine ⟨ordinary.locals_mono extension, ?_⟩
  intro root support inputSupport argumentsSupport
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  exact (checked root restricted inputSupport argumentsSupport).locals_mono extension support

/-- A complete application spine gives support for every batched argument. -/
theorem supported_app_arguments {arguments : List CVal}
    (support : ∀ elimination ∈ appElims arguments, Supported source allowed (.elim elimination)) :
    ∀ argument ∈ arguments, Supported source allowed (.value argument) := by
  intro argument member
  exact (support (.app argument) (List.mem_map.mpr ⟨argument, member, rfl⟩)).elim_argument

/-- Value batching at its first index supplies mixed-spine provenance. -/
theorem DependencyManyEvidence.elims {history W fn arguments frame result}
    (evidence : DependencyManyEvidence history W source fn arguments 0 frame result) :
    DependencyElimsEvidence history W source fn (appElims arguments) frame result := by
  obtain ⟨ordinary, checked⟩ := evidence
  refine ⟨by simpa using ordinary, ?_⟩
  intro root frameSupport fnSupport argumentsSupport
  simpa using checked root frameSupport fnSupport (supported_app_arguments argumentsSupport)

/-- Projection preparation retains its gate and scoped normalization on
exactly the intermediate value used by projection. -/
inductive ScopedProjPrep (W : World) (source : Reading V) (allowed : Name → Prop)
    (frame : Ctx) (input : CVal) : CVal → Prop where
  | reduced {result} : Reducible input → ScopedDerives W source allowed frame (.whnf input result) →
      ScopedProjPrep W source allowed frame input result
  | stuck : ¬ Reducible input → ScopedProjPrep W source allowed frame input input

/-- Projection preparation's provenance persists through local growth. -/
theorem ScopedProjPrep.locals_mono {W frame input result later}
    (prepared : ScopedProjPrep W source allowed frame input result)
    (growth : FrameExtends frame later) (support : Supported source allowed (.frame later)) :
    ScopedProjPrep W source allowed later input result := by
  cases prepared with
  | reduced gate checked => exact .reduced gate (checked.locals_mono growth support)
  | stuck gate => exact .stuck gate

/-- A prepared input retains support of the actual projection operand. -/
theorem ScopedProjPrep.result_support {W frame input result}
    (prepared : ScopedProjPrep W source allowed frame input result)
    (support : Supported source allowed (.value input)) : Supported source allowed (.value result) := by
  cases prepared with
  | reduced gate checked => exact checked.formSupport.child (by simp [subjectChildren, formSubjects])
  | stuck gate => exact support

/-- A projection following its actual reduction gate supplies one scoped
elimination, with the original input and named projection owner retained. -/
theorem ScopedProjPrep.project {W frame input prepared owner index result}
    (preparation : ScopedProjPrep W source allowed frame input prepared)
    (inputSupport : Supported source allowed (.value input))
    (ownerSupport : Supported source allowed (.name owner))
    (projected : ScopedDerives W source allowed frame (.project prepared owner index result)) :
    ScopedDerives W source allowed frame (.applyElims input [.proj owner index] result) := by
  have resultSupport : Supported source allowed (.value result) :=
    projected.formSupport.child (by simp [subjectChildren, formSubjects])
  have nil := ScopedDerives.elimsNil (W := W) projected.frameSupport
    (supported_apply_elims resultSupport (by simp) resultSupport)
  have support := supported_apply_elims (eliminations := [.proj owner index]) inputSupport (by
    intro elimination member
    simp only [List.mem_singleton] at member
    subst elimination
    intro n use
    cases use with
    | child member used =>
      simp only [subjectChildren, List.mem_singleton] at member
      subst_vars
      exact ownerSupport n used) resultSupport
  cases preparation with
  | reduced gate checked => exact .elimsProjRed gate checked projected nil projected.frameSupport support
  | stuck gate => exact .elimsProj gate projected nil projected.frameSupport support

/-- Preparation replay retains ordinary evidence and scoped normalization
for every supported frame and original function value. -/
def DependencyProjPrepEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (input result : CVal) (frame : Ctx) : Prop :=
  ProjPrep W frame input result ∧ ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame frame) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value input) →
    ScopedProjPrep W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) frame input result

/-- Preparation evidence persists with the companion cache's local table. -/
theorem dependency_prep_atOrigin_grow {history W ghost later origin frame input result}
    (evidence : AtOrigin ghost origin frame (DependencyProjPrepEvidence history W source input result))
    (growth : LocalTable.Grows ghost.locals later.locals) :
    AtOrigin later origin frame (DependencyProjPrepEvidence history W source input result) := by
  intro replay current permitted parameters scope
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  obtain ⟨ordinary, checked⟩ := evidence (replay.restrictTo ghost.locals) rfl
    (by cases origin <;> exact permitted) parameters scope
  refine ⟨ordinary.locals_mono extension, ?_⟩
  intro root support inputSupport
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  exact (checked root restricted inputSupport).locals_mono extension support

/-- Projection replay at a supported frame retains its operand and owner
through growth of the evaluator's actual local table. -/
theorem dependency_project_atOrigin_grow {history W ghost later origin frame input owner index result}
    (evidence : AtOrigin ghost origin frame (fun replay =>
      Derives W replay (.project input owner index result) ∧ ∀ root,
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value input) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.name owner) →
        DependencyDerives history root W source replay (.project input owner index result)))
    (growth : LocalTable.Grows ghost.locals later.locals) :
    AtOrigin later origin frame (fun replay =>
      Derives W replay (.project input owner index result) ∧ ∀ root,
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value input) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.name owner) →
        DependencyDerives history root W source replay (.project input owner index result)) := by
  intro replay current permitted parameters scope
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  obtain ⟨ordinary, checked⟩ := evidence (replay.restrictTo ghost.locals) rfl
    (by cases origin <;> exact permitted) parameters scope
  refine ⟨ordinary.locals_mono extension, ?_⟩
  intro root support inputSupport ownerSupport
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  exact (checked root restricted inputSupport ownerSupport).locals_mono extension support

end Kernel.Proof.ModelConstruction
