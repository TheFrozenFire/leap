import Proof.Inductive.ConstructorFieldArity
import Proof.Inductive.LocalTelescopeComplete

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Reusing captured closed parameters preserves the frame and supplies closed substitution values. -/
theorem ctor_parameter_callback_closed {initialTerms environment locals values} (params : Slice U32)
    (readings : List.Forall₂ (ExprReads initialTerms environment locals) params.val values)
    (closed : ∀ value ∈ values, value.bvarBound = 0) :
    ClosedTelescopeCallback
      inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error
      (fun captured _ => captured = params) (ParameterTelescopeAccept values) initialTerms environment locals := by
  refine ⟨ctor_parameter_callback params readings, ?_, ?_⟩
  · intro accumulated domain value accepted
    exact closed value (List.mem_of_getElem? accepted.symm)
  · intro before next position domain raw after next' expression call annotations reading bounded growth
    simp only [inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error.call_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.option.OptionShared0T.copied,
      Slice.getElem?_Usize_eq, bind_ok] at call
    dsimp! only at call
    obtain ⟨output, emitted, call⟩ := bind_eq_ok call
    cases Result.ok_injective emitted
    cases Result.ok_injective call
    exact annotations

/-- Both executed phases of constructor-field opening preserve closed local annotations: first all supplied parameters are substituted, then every field domain is instantiated before allocation. The residual is closed as well. -/
theorem ctor_fields_annotations_closed {before after ctor params fields rest environment locals source values}
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (environmentEq : before.en.env = environment)
    (invariant : Terms.StoreInvariant before.en.t environment locals)
    (reading : ExprReads before.en.t environment locals ctor.d.ty source)
    (paramsRead : List.Forall₂ (ExprReads before.en.t environment locals) params.val values)
    (parametersClosed : ∀ value ∈ values, value.bvarBound = 0)
    (annotations : FrameAnnotationsClosed before.en.t environment locals before.en.locals.val)
    (closed : source.bvarBound = 0)
    (run : inductive.ctor_fields before ctor params = ok (.Ok (fields, rest), after)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    FrameAnnotationsClosed after.en.t environment locals after.en.locals.val ∧
    ∃ result, ExprReads after.en.t environment locals rest result ∧ result.bvarBound = 0 := by
  unfold inductive.ctor_fields at run
  obtain ⟨⟨verdict, middle⟩, parameters, run⟩ := bind_eq_ok run
  cases verdict with
  | Err error => simp at run
  | Ok pair =>
    rcases pair with ⟨used, tail⟩
    obtain ⟨environmentMiddle, invariantMiddle, firstGrowth, annotationsMiddle, result, tailRead, tailClosed⟩ :=
      checker_telescope_annotations_closed (ctor_parameter_callback_closed params paramsRead parametersClosed)
        environmentEq rfl invariant reading annotations closed parameters
    dsimp! only at run
    split at run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      simp at run
    · obtain ⟨environmentAfter, invariantAfter, lastGrowth, annotationsAfter, residual, resultRead, resultClosed⟩ :=
        checker_telescope_annotations_closed (ctor_field_local_opening.closed names total)
          environmentMiddle trivial invariantMiddle tailRead annotationsMiddle tailClosed run
      exact ⟨environmentAfter, invariantAfter, Terms.readingExtends_trans firstGrowth lastGrowth,
        annotationsAfter, residual, resultRead, resultClosed⟩

end Kernel.Proof.Inductive
