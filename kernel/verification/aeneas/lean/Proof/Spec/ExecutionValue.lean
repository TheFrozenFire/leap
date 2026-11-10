import Proof.Spec.ExecutionContracts

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
universe v
variable {V : Type v} {source : Reading V}

/-- A unary value operation retains ordinary replay and a dependency-support
transformer for every root at the same result code and replay frame. -/
def DependencyValueEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (input : CVal) (judgment : Form) (frame : Ctx) : Prop :=
  Derives W frame judgment ∧ ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame frame) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value input) →
    DependencyDerives history root W source frame judgment

/-- A unary operation's companion induction contract retains cache provenance
and frame support even on errors. Its scoped result uses the actual code. -/
def DependencyValueSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey) (judgment : CVal → CVal → Form)
    (operation : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self value out, operation self value = ok out →
    ∀ ghost frame input, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) value input → input.Below frame.depth →
      ghost.UsableVal frame value →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost => ValOut input.Below (ghost.handles.val value)
          (fun replay result => DependencyValueEvidence history W source input (judgment input result) replay)
          laterFrame laterGhost)

/-- Unary provenance replays after ghost-local growth, requiring support of
the later frame rather than assuming new local annotations are irrelevant. -/
theorem dependency_value_atOrigin_grow {history W ghost later origin frame input judgment}
    (evidence : AtOrigin ghost origin frame
      (DependencyValueEvidence history W source input judgment))
    (growth : LocalTable.Grows ghost.locals later.locals) :
    AtOrigin later origin frame (DependencyValueEvidence history W source input judgment) := by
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

end Kernel.Proof.ModelConstruction
