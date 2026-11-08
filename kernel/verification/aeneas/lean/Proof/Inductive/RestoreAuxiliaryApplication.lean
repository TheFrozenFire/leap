import Proof.Inductive.RestoreTemplateRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The auxiliary continuation closes its template over saved parameters, substitutes restored parameter arguments, and applies the restored suffix. -/
noncomputable def restoreAuxiliaryApplication (nested : inductive.Nested) (before : parse.Input)
    (e f : U32) (args : small_args.Arguments) (key : U32)
    (us : expr_ast.universe_args.UniverseArgs) (aux body : U32) (recmap : Slice (U32 × U32)) :
    Result (core.result.Result U32 error_ast.Error × parse.Input) := do
  let values ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
  if Slice.len values < nested.np then
    let error ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str
      (toStr "auxiliary nested occurrence missing parameters")
    ok (.Err error, before)
  else
    let (template, middle) ← inductive.Nested.bind nested before body true
    let initial ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32)
      values {«end» := nested.np}
    let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter initial
    let (verdict, after) ← inductive.Nested.restore_loop recmap nested middle e f args key key us
      aux body template template initial values iter
    ok (verdict, after)

/-- An auxiliary application implements the mathematical restoration template, with exact parameter-prefixCall length and ordered recursive restoration of the suffix. -/
theorem restore_auxiliary_application_refines {locals nested recmap m before after e f args key us aux body result
    nm levels xs source}
    (children : ∀ expr ∈ xs, BodyRestorationAt nested recmap m locals expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (wf : Terms.ArgsWF args)
    (bodyRead : ExprReads before.t before.env locals body source)
    (argumentReads : List.Forall₂ (ExprReads before.t before.env locals) (Terms.argsData args) xs)
    (noRecursor : m.recursors.find? (fun p => p.1 == nm) = none)
    (template : m.template nm = some (bindLambda m.parameters source))
    (h : restoreAuxiliaryApplication nested before e f args key us aux body recmap = ok (.Ok result, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, ExprReads after.t before.env locals result restored ∧
      Restores m (apps (.const nm levels) xs) restored := by
  unfold restoreAuxiliaryApplication at h
  obtain ⟨values, view, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  · next enough =>
    have count : nested.np.val ≤ xs.length := by
      have len := argumentReads.length_eq
      rw [← arguments_slice wf view] at len
      change ¬ (Slice.len values).val < nested.np.val at enough
      simp only [Slice.len, Slice.length] at enough
      scalar_tac
    obtain ⟨⟨templateHandle, middle⟩, binding, h⟩ := bind_eq_ok h
    obtain ⟨types, agreement⟩ := model.closingTypes
    obtain ⟨frame1, inv1, growth1, templateRead⟩ := nested_bind_spec types model.names hw bodyRead
      model.bounded model.parameters agreement binding
    have environment : middle.env = before.env := by rw [frame1]
    obtain ⟨initial, prefixCall, h⟩ := bind_eq_ok h
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
    obtain ⟨⟨verdict, final⟩, restoration, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have restoreCall : inductive.Nested.restore_loop recmap nested middle e f args key key us aux body
        templateHandle templateHandle initial values {slice := initial, i := 0} = ok (.Ok result, after) := restoration
    obtain ⟨frame2, inv2, growth2, parameters', suffix', output, restoredParams, restoredSuffix, instantiated, outputRead⟩ :=
      restore_template_loop_refines middle result after e f args key key us aux body templateHandle templateHandle
        initial values _ (bindLambda m.parameters source) (xs.take nested.np.val) (xs.drop nested.np.val)
        (fun expr member => children expr (by simpa only [List.take_append_drop] using member))
        (by simpa only [environment] using model.mono growth1)
        (by simpa only [environment] using inv1)
        (by simpa only [↓reduceIte, environment] using templateRead) wf
        (by
          simp only [List.drop_zero, argument_prefix wf view prefixCall]
          simpa only [environment] using (List.forall₂_take nested.np.val argumentReads).imp (fun _ _ r => r.mono growth1))
        (by simpa only [environment] using (List.forall₂_drop nested.np.val argumentReads).imp (fun _ _ r => r.mono growth1)) restoreCall
    refine ⟨?_, ?_, ?_, apps output suffix', ?_, ?_⟩
    · rw [frame2, frame1]
    · simpa only [environment] using inv2
    · exact Terms.readingExtends_trans growth1 (by simpa only [environment] using growth2)
    · simpa only [environment] using outputRead
    · have restored : Restores m (apps (.const nm levels) (xs.take nested.np.val ++ xs.drop nested.np.val))
          (apps output suffix') :=
        .auxiliary noRecursor template (by simpa only [List.length_take, Nat.min_eq_left count] using model.count)
          restoredParams restoredSuffix instantiated
      simpa only [List.take_append_drop] using restored

end Kernel.Proof.Inductive
