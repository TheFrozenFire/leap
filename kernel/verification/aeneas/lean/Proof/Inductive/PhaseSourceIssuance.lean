import Proof.Inductive.ConstructorPhaseBounds
import Proof.Inductive.RestoredTypeChecking

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Actual ordered full checks issue their source bodies and preserve the
complete readable state and all reused-store initialization bounds. Input
scoping follows from the recorded closed syntax readings. -/
theorem CheckSequence.bounded_state {names before after entries}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (checks : CheckSequence before entries after)
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (readings : ∀ entry ∈ entries, ∃ expression,
      ExprReads before.en.t before.en.env noLocals entry.2 expression) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      ∀ entry ∈ entries, Nonempty (CheckedBody target.world state.frame.params entry.2) := by
  obtain ⟨target, extension, _, retained, evidence⟩ := constructorState_post state
    (checks.refines_bounded (issuedCheckCalls_of_core core gate readback) state.invariant
      (inv_closed state.invariant) bounds state.ambient state.store.terms state.telescope
      state.invariant.store.rootEnv (by trivial) (by
        intro entry member
        obtain ⟨expression, reading⟩ := readings entry member
        exact checker_input_scoping_of_inv state.invariant state.telescope
          (exprReads_assignment_mono reading (by intro index type absent; cases absent))))
  refine ⟨target, extension, retained, ?_⟩
  rw [List.forall_iff_forall_mem] at evidence
  intro entry member
  obtain ⟨expression, reading⟩ := readings entry member
  exact (evidence entry member).checkedBody target.invariant (reading.mono extension.reading)
    extension.frame.params

/-- Constructor signature rechecking issues persistent constructor-type source
certificates and all bounds required by the following installer phase. -/
theorem ctor_types_source_certificates {names before after constructors}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (readings : ∀ ctor ∈ constructors.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (run : inductive.ctor_types before constructors = ok (.Ok (), after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      ∀ ctor ∈ constructors.val,
        Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  obtain ⟨target, extension, _, retained, certificates⟩ := constructorState_post state
    (ctor_types_bounded_checkedBodies (issuedCheckCalls_of_core core gate readback) run
      state.invariant (inv_closed state.invariant) bounds state.ambient state.store.terms
      state.telescope state.invariant.store.rootEnv rfl (by
        intro ctor member
        obtain ⟨expression, reading⟩ := readings ctor member
        exact checker_input_scoping_of_inv state.invariant state.telescope
          (exprReads_assignment_mono reading (by intro index type absent; cases absent))) readings)
  exact ⟨target, extension, retained, certificates⟩

/-- Restored declaration checking issues its signature and every proposed rule
body from their executed full checks, preserving the state needed for the
subsequent pre-activation computation phase. -/
theorem restored_types_source_certificates {names before after declaration}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (signature : ∃ expression, ExprReads before.en.t before.en.env noLocals declaration.ty expression)
    (rhs : ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, ∃ expression,
        ExprReads before.en.t before.en.env noLocals rule.rhs expression)
    (run : inductive.restored_types before declaration = ok (.Ok (), after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      Nonempty (CheckedBody target.world state.frame.params declaration.ty) ∧
      ∀ np ni nm minors rules k parent,
        declaration.kind = .Recursor np ni nm minors rules k parent →
        ∀ rule ∈ rules.val, Nonempty (CheckedBody target.world state.frame.params rule.rhs) := by
  have readings : ∀ entry ∈ restoredTypeChecks declaration, ∃ expression,
      ExprReads before.en.t before.en.env noLocals entry.2 expression := by
    intro entry member
    simp only [restoredTypeChecks, List.mem_cons] at member
    rcases member with rfl | member
    · exact signature
    · cases kind : declaration.kind <;> simp only [kind, List.not_mem_nil] at member
      case Recursor np ni nm minors rules k parent =>
        obtain ⟨rule, included, rfl⟩ := List.mem_map.mp member
        exact rhs _ _ _ _ _ _ _ kind rule included
  obtain ⟨target, extension, retained, certificates⟩ :=
    (restored_types_spec run).bounded_state core readback gate state bounds readings
  refine ⟨target, extension, retained, certificates (.sort, declaration.ty) (by simp [restoredTypeChecks]), ?_⟩
  intro np ni nm minors rules k parent kind rule member
  exact certificates (.term, rule.rhs) (by
    simp only [restoredTypeChecks, kind, List.mem_cons, List.mem_map]
    exact .inr ⟨rule, member, rfl⟩)

end Kernel.Proof.Inductive
