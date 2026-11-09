import Proof.Inductive.GenerateInstallation
import Proof.Inductive.SuppliedCheckingFrame
import Proof.Inductive.ValidationFrame
import Proof.Inductive.IteratorQuantifiers
import Proof.Inductive.InputPreparationFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem flags_guard {a b c d : Bool}
    (h : (if a != b then true else c != d) = false) : a = b ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem recursion_predicate (recursive reflexive : Bool) (i : inductive.Ind) :
    inductive.add.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut (recursive, reflexive) i =
      ok ((if i.recursive != recursive then true else i.reflexive != reflexive), (recursive, reflexive)) := by
  simp only [inductive.add.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only
  split <;> rfl

/-- Executed preparation of an inductive block retains its first formal
parameter vector, universe construction and reserved-name allocation. -/
structure InstallerPreparation (before prepared : parse.Input)
    (inds : Slice inductive.Ind) (recnames : Slice U32) where
  store : nbe.Store
  default : nbe.Store.Insts.CoreDefaultDefault.default = ok store
  first : inductive.Ind
  firstRead : Slice.index_usize inds 0#usize = ok first
  levels : alloc.vec.Vec U32
  terms : term.Terms
  construction : term.Terms.param_levels before.t first.d.params.deref = ok (levels, terms)
  names : Slice U32
  allocated : alloc.vec.Vec U32
  allocatedRead : allocated.deref = recnames
  naming : inductive.reserved_recursor_names {before with t := terms, checks := store}
    names = ok (allocated, prepared)

/-- The public inductive installer generates its recursors, verifies every supplied replacement, and validates the reserved declarations. The final environment differs from generation's environment exactly by the verified source replacements. -/
theorem add_installation {before after value}
    (h : inductive.add before value = ok (.Ok (), after)) :
    ∃ prepared generatedState verified inds ctors recnames supplied names generated recursive reflexive used ds,
      inductive.generate_nested prepared inds ctors recnames =
        ok (.Ok (generated, recursive, reflexive), generatedState) ∧
      inductive.verify_recs generatedState supplied generated.deref names = ok (.Ok (), verified) ∧
      inductive.validate_all verified used = ok (.Ok (), after) ∧
      suppliedDeclarations generated.val supplied.val = some ds ∧
      PrunedOverrides generatedState.env after.env ds generated.val ∧
      (∀ former ∈ inds.val, former.recursive = recursive ∧ former.reflexive = reflexive) ∧
      (∀ declaration ∈ generated.val,
        lookupDecl generatedState.env declaration.name = ok (some declaration)) ∧
      prepared.env.decls.contents = before.env.decls.contents ∧
      Nonempty (InstallerPreparation before prepared inds recnames) := by
  unfold inductive.add at h
  obtain ⟨initialStore, defaultStore, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  cases shape with
  | Err error => simp at h
  | Ok _ =>
    obtain ⟨types, _, h⟩ := bind_eq_ok h
    cases types with
    | Err error => simp at h
    | Ok types =>
      obtain ⟨⟨readTypes, parsedTypes⟩, readTypesCall, h⟩ := bind_eq_ok h
      cases readTypes with
      | Err error => simp at h
      | Ok inds =>
        obtain ⟨empty, _, h⟩ := bind_eq_ok h
        cases empty with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          simp at h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          iterate 2
            obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨blockNames, _, h⟩ := bind_eq_ok h
          obtain ⟨first, firstRead, h⟩ := bind_eq_ok h
          obtain ⟨formalParameters, copiedParameters, h⟩ := bind_eq_ok h
          have formalEq := Reader.vec_clone_result (clone := core.clone.CloneU32)
            (fun _ => rfl) copiedParameters
          subst formalParameters
          obtain ⟨⟨levels, terms⟩, construction, h⟩ := bind_eq_ok h
          obtain ⟨ctorRecords, _, h⟩ := bind_eq_ok h
          cases ctorRecords with
          | Err error => simp at h
          | Ok ctorRecords =>
            obtain ⟨⟨readCtors, parsedCtors⟩, readCtorsCall, h⟩ := bind_eq_ok h
            cases readCtors with
            | Err error => simp at h
            | Ok ctors =>
              obtain ⟨order, _, h⟩ := bind_eq_ok h
              split at h
              · obtain ⟨_, _, h⟩ := bind_eq_ok h
                simp at h
              · obtain ⟨ordered, _, h⟩ := bind_eq_ok h
                cases ordered with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  simp at h
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨recRecords, _, h⟩ := bind_eq_ok h
                  cases recRecords with
                  | Err error => simp at h
                  | Ok recRecords =>
                    obtain ⟨⟨readRecs, parsedRecs⟩, readRecsCall, h⟩ := bind_eq_ok h
                    cases readRecs with
                    | Err error => simp at h
                    | Ok supplied =>
                      obtain ⟨reserved, _, h⟩ := bind_eq_ok h
                      cases reserved with
                      | Err error => simp at h
                      | Ok used =>
                        obtain ⟨metadata, _, h⟩ := bind_eq_ok h
                        cases metadata with
                        | Err error => simp at h
                        | Ok _ =>
                          obtain ⟨parameters, _, h⟩ := bind_eq_ok h
                          cases parameters with
                          | Err error => simp at h
                          | Ok _ =>
                            obtain ⟨nestedNames, _, h⟩ := bind_eq_ok h
                            cases nestedNames with
                            | Err error => simp at h
                            | Ok _ =>
                              obtain ⟨⟨recnames, prepared⟩, namingCall, h⟩ := bind_eq_ok h
                              obtain ⟨namesChecked, _, h⟩ := bind_eq_ok h
                              cases namesChecked with
                              | Err error => simp at h
                              | Ok _ =>
                                obtain ⟨⟨generatedResult, generatedState⟩, generation, h⟩ := bind_eq_ok h
                                cases generatedResult with
                                | Err error => simp at h
                                | Ok generatedResult =>
                                  rcases generatedResult with ⟨generated, recursive, reflexive⟩
                                  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                                  obtain ⟨mismatchIterator, mismatchIteratorRead, h⟩ := bind_eq_ok h
                                  cases Result.ok_injective mismatchIteratorRead
                                  obtain ⟨⟨mismatch, mismatchRest⟩, mismatchCheck, h⟩ := bind_eq_ok h
                                  cases mismatch with
                                  | true =>
                                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                                    simp at h
                                  | false =>
                                    have flags := slice_any_spec
                                      inductive.add.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                                      (recursive, reflexive)
                                      (fun i : inductive.Ind => if i.recursive != recursive then true else i.reflexive != reflexive)
                                      (recursion_predicate recursive reflexive) _ _ _ mismatchCheck
                                    obtain ⟨⟨verifiedResult, verified⟩, verification, h⟩ := bind_eq_ok h
                                    cases verifiedResult with
                                    | Err error => simp at h
                                    | Ok _ =>
                                      obtain ⟨ds, declarations, replacements⟩ := verify_recs_installation verification
                                      have finalFrame := congrArg parse.Input.env (validate_all_frame h)
                                      refine ⟨prepared, generatedState, verified, _, _, _, _, _, generated,
                                        recursive, reflexive, used, ds, generation, verification, h,
                                        ?_, ?_, ?_, generate_nested_recursors_installed generation, ?_⟩
                                      · simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using declarations
                                      · simpa only [finalFrame, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using replacements
                                      · intro former member
                                        have result := List.any_eq_false.mp flags.symm former
                                          (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using member)
                                        exact flags_guard (by simpa only [Bool.not_eq_true] using result)
                                      · constructor
                                        · have typeFrame := read_inds_frame readTypesCall
                                          have ctorFrame := read_ctors_frame readCtorsCall
                                          have recFrame := read_recs_frame readRecsCall
                                          have namingFrame := reserved_recursor_names_declarations namingCall
                                          simpa only [recFrame, ctorFrame, typeFrame] using
                                            congrArg (·.contents) namingFrame
                                        · refine ⟨⟨initialStore, defaultStore, first, ?_, levels, terms, ?_, blockNames.deref, recnames, rfl, ?_⟩⟩
                                          · simpa only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
                                              Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using firstRead
                                          · simpa only [read_inds_frame readTypesCall] using construction
                                          · simpa only [read_recs_frame readRecsCall, read_ctors_frame readCtorsCall,
                                              read_inds_frame readTypesCall] using namingCall

end Kernel.Proof.Inductive
