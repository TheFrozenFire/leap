import Proof.Inductive.GenerateInstallation
import Proof.Inductive.GeneratedRecursorKinds
import Proof.Inductive.SuppliedCheckingFrame
import Proof.Inductive.ValidationFrame
import Proof.Inductive.IteratorQuantifiers
import Proof.Inductive.InputPreparationFrame
import Proof.Inductive.BlockHeader
import Proof.Inductive.InductiveMetadataInstallation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem flags_guard {a b c d : Bool}
    (h : (if a != b then true else c != d) = false) : a = b ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem recursion_predicate (recursive reflexive : Bool) (i : inductive.Ind) :
    inductive.check_block.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut (recursive, reflexive) i =
      ok ((if i.recursive != recursive then true else i.reflexive != reflexive), (recursive, reflexive)) := by
  simp only [inductive.check_block.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool.call_mut]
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

/-- Every supplied replacement uses the name of a generated declaration. -/
private theorem supplied_declaration_sources {generated actuals ds}
    (selected : suppliedDeclarations generated actuals = some ds) :
    ∀ d ∈ ds, ∃ expected ∈ generated, expected.name = d.name := by
  induction actuals generalizing ds with
  | nil => simp only [suppliedDeclarations, Option.some.injEq] at selected; subst ds; simp
  | cons actual rest ih =>
    cases found : generated.find? (fun d => decide (d.name = actual.d.name)) with
    | none => simp [suppliedDeclarations, found] at selected
    | some expected =>
      cases tail : suppliedDeclarations generated rest with
      | none => simp [suppliedDeclarations, found, tail] at selected
      | some remaining =>
        simp only [suppliedDeclarations, found, tail, Option.bind_some, Option.some.injEq] at selected
        cases Option.some.inj selected
        intro d member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨expected, List.mem_of_find?_eq_some found, by simpa [suppliedDeclaration] using List.find?_some found⟩
        · exact ih tail d member

/-- The export mode retains the executed preparation, generation, replacement, computed-metadata installation and final validation calls. -/
theorem check_block_export_stages {before after inds ctors header supplied}
    (h : inductive.check_block before inds ctors header (.Export supplied) = ok (.Ok (), after)) :
    ∃ prepared recnames generatedState verified finalized generated recursive reflexive nested used,
      inductive.reserved_recursor_names before header.names.deref = ok (recnames, prepared) ∧
      inductive.check_ind_metadata inds.deref header.np header.ps.deref header.names.deref = ok (.Ok ()) ∧
      inductive.generate_nested prepared inds.deref ctors.deref recnames.deref (.Export supplied) =
        ok (.Ok (generated, recursive, reflexive, nested), generatedState) ∧
      inductive.verify_recs generatedState supplied.deref generated.deref header.names.deref = ok (.Ok (), verified) ∧
      inductive.install_inductive_metadata verified inds.deref recursive reflexive nested = ok finalized ∧
      inductive.validate_all finalized used = ok (.Ok (), after) ∧
      (∀ former ∈ inds.val, former.recursive = recursive ∧ former.reflexive = reflexive) ∧
      (∀ former ∈ inds.val, former.d.params.val = header.ps.val) ∧
      ∀ ctor ∈ ctors.val, ctor.d.params.val = header.ps.val := by
  unfold inductive.check_block at h
  dsimp! only at h
  simp only [Aeneas.Std.bind_assoc] at h
  obtain ⟨reserved, _, h⟩ := bind_eq_ok h
  cases reserved with
  | Err error => simp at h
  | Ok used =>
    dsimp! only at h
    simp only [bind_ok] at h
    obtain ⟨metadata, metadataCheck, h⟩ := bind_eq_ok h
    cases metadata with
    | Err error => simp at h
    | Ok unit =>
      obtain ⟨parameters, parametersCheck, h⟩ := bind_eq_ok h
      cases parameters with
      | Err error => simp at h
      | Ok unit =>
        obtain ⟨nestedNames, _, h⟩ := bind_eq_ok h
        cases nestedNames with
        | Err error => simp at h
        | Ok unit =>
          obtain ⟨⟨recnames, prepared⟩, naming, h⟩ := bind_eq_ok h
          obtain ⟨namesChecked, _, h⟩ := bind_eq_ok h
          cases namesChecked with
          | Err error => simp at h
          | Ok unit =>
            obtain ⟨⟨generatedResult, generatedState⟩, generation, h⟩ := bind_eq_ok h
            cases generatedResult with
            | Err error => simp at h
            | Ok result =>
              rcases result with ⟨generated, recursive, reflexive, nested⟩
              dsimp! only at h
              obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
              cases Result.ok_injective iteration
              obtain ⟨⟨mismatch, rest⟩, comparison, h⟩ := bind_eq_ok h
              dsimp! only at h
              cases mismatch with
              | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
              | false =>
                have flags := slice_any_spec
                  inductive.check_block.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                  (recursive, reflexive)
                  (fun i : inductive.Ind => if i.recursive != recursive then true else i.reflexive != reflexive)
                  (recursion_predicate recursive reflexive) _ _ _ comparison
                obtain ⟨⟨verdict, verified⟩, verification, h⟩ := bind_eq_ok h
                cases verdict with
                | Err error => simp at h
                | Ok unit =>
                  obtain ⟨finalized, installation, h⟩ := bind_eq_ok h
                  refine ⟨prepared, recnames, generatedState, verified, finalized, generated,
                    recursive, reflexive, nested, used, naming, metadataCheck, generation,
                    verification, installation, h, ?_, fun former member => ?_, fun ctor member => ?_⟩
                  rotate_left
                  · exact (check_ind_metadata_spec metadataCheck former
                      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using member)).2.2.trans
                      (by simp only [alloc.vec.Vec.deref, Slice.from_val])
                  · exact (check_ctor_params_spec parametersCheck ctor
                      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using member)).1.trans
                      (by simp only [alloc.vec.Vec.deref, Slice.from_val])
                  intro former member
                  have result := List.any_eq_false.mp flags.symm former
                    (by simpa only [alloc.vec.Vec.deref, Slice.from_val, List.drop_zero] using member)
                  exact flags_guard (by simpa only [Bool.not_eq_true] using result)

/-- The public inductive installer generates its recursors, verifies every supplied replacement, and validates the reserved declarations. The final environment differs from generation's environment exactly by the verified source replacements. -/
theorem add_installation {before after value}
    (h : inductive.add before value = ok (.Ok (), after)) :
    ∃ prepared generatedState verified inds ctors recnames supplied names generated recursive reflexive nested used ds,
      inductive.generate_nested prepared inds ctors recnames (.Export supplied) =
        ok (.Ok (generated, recursive, reflexive, nested), generatedState) ∧
      inductive.verify_recs generatedState supplied.deref generated.deref names = ok (.Ok (), verified) ∧
      (∃ finalized, inductive.validate_all finalized used = ok (.Ok (), after) ∧
        ∀ n, lookupDecl finalized.env n = lookupDecl verified.env n) ∧
      suppliedDeclarations generated.val supplied.val = some ds ∧
      PrunedOverrides generatedState.env after.env ds generated.val ∧
      (∀ former ∈ inds.val, former.recursive = recursive ∧ former.reflexive = reflexive) ∧
      (∀ declaration ∈ generated.val,
        lookupDecl generatedState.env declaration.name = ok (some declaration)) ∧
      prepared.env.decls = before.env.decls ∧
      Nonempty (InstallerPreparation before prepared inds recnames) := by
  unfold inductive.add at h
  obtain ⟨initialStore, defaultStore, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  cases shape with
  | Err error => simp at h
  | Ok unit =>
    obtain ⟨types, _, h⟩ := bind_eq_ok h
    cases types with
    | Err error => simp at h
    | Ok types =>
      obtain ⟨⟨readTypes, parsedTypes⟩, readTypesCall, h⟩ := bind_eq_ok h
      have frame := read_inds_frame readTypesCall
      subst parsedTypes
      cases readTypes with
      | Err error => simp at h
      | Ok inds =>
        obtain ⟨⟨headerResult, headerInput⟩, headerCall, h⟩ := bind_eq_ok h
        cases headerResult with
        | Err error => simp at h
        | Ok header =>
          obtain ⟨first, terms, head, np, ps, orderedNames, construction, headerFrame⟩ := block_header_spec headerCall
          obtain ⟨ctorRecords, _, h⟩ := bind_eq_ok h
          cases ctorRecords with
          | Err error => simp at h
          | Ok ctorRecords =>
            obtain ⟨⟨readCtors, parsedCtors⟩, readCtorsCall, h⟩ := bind_eq_ok h
            have frame := read_ctors_frame readCtorsCall
            subst parsedCtors
            cases readCtors with
            | Err error => simp at h
            | Ok ctors =>
              obtain ⟨ordered, _, h⟩ := bind_eq_ok h
              cases ordered with
              | Err error => simp at h
              | Ok ctors =>
                obtain ⟨recRecords, _, h⟩ := bind_eq_ok h
                cases recRecords with
                | Err error => simp at h
                | Ok recRecords =>
                  obtain ⟨⟨readRecs, parsedRecs⟩, readRecsCall, h⟩ := bind_eq_ok h
                  have frame := read_recs_frame readRecsCall
                  subst parsedRecs
                  cases readRecs with
                  | Err error => simp at h
                  | Ok supplied =>
                    obtain ⟨prepared, recnames, generatedState, verified, finalized, generated,
                      recursive, reflexive, nested, used, naming, metadataCheck, generation,
                      verification, installation, validation, flags, -, -⟩ := check_block_export_stages h
                    obtain ⟨ds, declarations, replacements⟩ := verify_recs_installation verification
                    obtain ⟨generatedFirst, generatedNames, generatedHead, generatedNamesEq, additions, _⟩ :=
                      generate_nested_declarations generation
                    have firstEq : generatedFirst = first := Result.ok_injective (generatedHead.symm.trans head)
                    subst generatedFirst
                    have metadata := check_ind_metadata_spec metadataCheck
                    have nestedEq := generate_nested_export_count generation
                    have present := generate_nested_recursors_installed generation
                    have installedKinds := generate_nested_recursor_kinds generation
                    simp only [alloc.vec.Vec.deref, Slice.from_val] at declarations replacements metadata nestedEq additions
                    have replacedTargets : ∀ d ∈ ds, ∃ previous,
                        lookupDecl generatedState.env d.name = ok (some previous) ∧ ¬ MetadataTarget previous := by
                      intro d member
                      obtain ⟨expected, included, equal⟩ := supplied_declaration_sources declarations d member
                      refine ⟨expected, ?_, installedKinds.not_target expected included⟩
                      rw [← equal]
                      exact present expected included
                    have sameLookup : ∀ n, lookupDecl finalized.env n = lookupDecl verified.env n := by
                      apply install_inductive_metadata_lookup installation
                      intro i member
                      have inputMember : i ∈ inds.val := by simpa only [alloc.vec.Vec.deref, Slice.from_val] using member
                      have ip := metadata i inputMember
                      have ir := flags i inputMember
                      have inode := nestedEq i inputMember
                      have inames : i.all = generatedNames := alloc.vec.Vec.ext _ _
                        (ip.2.1.trans (by simpa only [alloc.vec.Vec.deref, Slice.from_val, orderedNames] using generatedNamesEq.symm))
                      have eqFormer : computedFormerDeclaration i recursive reflexive nested =
                          formerDeclaration first.params generatedNames recursive i := by
                        simp only [computedFormerDeclaration, formerDeclaration, ← np, ip.1,
                          inames, ir.1, ir.2, inode]
                      rw [eqFormer]
                      apply replacements.retains_target
                        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using present)
                        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using installedKinds)
                        replacedTargets
                        (additions.present _ (List.mem_append_left _ (List.mem_append_left _
                          (List.mem_map.mpr ⟨i, inputMember, rfl⟩))))
                        (by simp [MetadataTarget, formerDeclaration])
                    have finalEnv := congrArg parse.Input.env (validate_all_frame validation)
                    have finalLookup : ∀ n, lookupDecl after.env n = lookupDecl verified.env n := by
                      intro n; rw [finalEnv]; exact sameLookup n
                    refine ⟨prepared, generatedState, verified, inds.deref, ctors.deref,
                      recnames.deref, supplied, header.names.deref, generated, recursive, reflexive,
                      nested, used, ds, generation, verification, ⟨finalized, validation, sameLookup⟩,
                      ?_, ?_, (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using flags), present, ?_, ?_⟩
                    · simpa only [alloc.vec.Vec.deref, Slice.from_val] using declarations
                    · obtain ⟨middle, removed, replacement, removal, sources⟩ := replacements
                      exact ⟨middle, removed, replacement, fun n => (finalLookup n).trans (removal n), sources⟩
                    · rw [reserved_recursor_names_declarations naming, headerFrame]
                    · refine ⟨⟨initialStore, defaultStore, first, head, header.levels, terms,
                        construction, header.names.deref, recnames, rfl, ?_⟩⟩
                      simpa only [headerFrame] using naming

end Kernel.Proof.Inductive
