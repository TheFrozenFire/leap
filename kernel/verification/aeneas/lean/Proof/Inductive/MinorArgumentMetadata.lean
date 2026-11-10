import Proof.Inductive.RecursorRuleMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 100000000

/-- The early-return branch of minor-premise construction contains only a Rust error. A successful premise always comes from the completed field traversal. -/
theorem minor_premise_loop_error (inds : Slice inductive.Ind) (params levels motives : Slice U32)
    (fields : alloc.vec.Vec U32) (mt : U32) :
    ∀ iter before ihs recursive opened verdict after,
      inductive.minor_premise_loop inds params levels motives iter before fields mt ihs recursive opened =
          ok (.inr (verdict, after)) →
      ∀ value, verdict ≠ .Ok value := by
  partial_induct inductive.minor_premise_loop
  intro rec ih iter before ihs recursive opened verdict after h
  dsimp only at h
  repeat' dependency_step h
  all_goals first
    | exact ih _ _ _ _ _ _ _ h
    | (cases Result.ok_injective h; simp)
    | simp at h

/-- Every successful minor premise retains exactly the opened constructor fields returned by its initial field-extraction call. -/
theorem minor_premise_fields {before ctor shapes inds params levels motives minor fields recursive after}
    (h : inductive.minor_premise before ctor shapes inds params levels motives =
      ok (.Ok (minor, fields, recursive), after)) :
    ∃ rest checked,
      inductive.ctor_fields before ctor params = ok (.Ok (fields, rest), checked) := by
  unfold inductive.minor_premise at h
  obtain ⟨⟨opened, checked⟩, call, h⟩ := bind_eq_ok h
  cases opened with
  | Err error => simp at h
  | Ok opened =>
    rcases opened with ⟨sourceFields, rest⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    obtain ⟨⟨application, checked'⟩, _, h⟩ := bind_eq_ok h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases application with
    | none =>
      simp only [core.option.Option.ok_or, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some application =>
      simp only [core.option.Option.ok_or, bind_ok] at h
      rcases application with ⟨idx, indices⟩
      try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      iterate 9
        obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨result, loop, h⟩ := bind_eq_ok h
      cases result with
      | inl completed =>
        cases Result.ok_injective h
        exact ⟨rest, checked, call⟩
      | inr early =>
        cases Result.ok_injective h
        exact False.elim (minor_premise_loop_error _ _ _ _ _ _ _ _ _ _ _ _ _ loop _ rfl)

/-- A constructor's field vector is witnessed by an actual successful field-extraction call. The retained checker state permits later clients to discharge the count from its source readings and store invariant. -/
def ConstructorFieldsExtracted (params : Slice U32) (ctor : inductive.Ctor)
    (arguments : ConstructorArguments) : Prop :=
  ∃ before rest after,
    inductive.ctor_fields before ctor params = ok (.Ok (arguments.1, rest), after)

private theorem forall₂_zip_fst {α β γ : Type} {R : α → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, xs.length ≤ ys.length →
      List.Forall₂ (fun (pair : α × β) z => R pair.1 z) (xs.zip ys) zs → List.Forall₂ R xs zs
  | [], _, _, _, related => by cases related; exact .nil
  | _ :: _, [], _, bound, _ => by simp at bound
  | _ :: _, _ :: _, _, bound, .cons head tail =>
    .cons head (forall₂_zip_fst (by simp at bound; omega) tail)

/-- The minor-premise loop appends one minor and one argument certificate per remaining constructor paired with its field shapes, in constructor order. Every field vector is the output of an actual constructor-field extraction. -/
theorem minor_premises_loop_arguments (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ iter before accumulated arguments minors result after,
      inductive.minor_premises_loop inds params levels motives iter before accumulated arguments =
        ok (.Ok (minors, result), after) →
      ∃ addedMinors addedArguments,
        minors.val = accumulated.val ++ addedMinors ∧
        result.val = arguments.val ++ addedArguments ∧
        addedMinors.length = addedArguments.length ∧
        List.Forall₂ (fun (pair : inductive.Ctor × alloc.vec.Vec (Option U32)) argument =>
            ConstructorFieldsExtracted params pair.1 argument)
          ((iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i)) addedArguments := by
  partial_induct inductive.minor_premises_loop
  intro rec ih iter before accumulated arguments minors result after h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  obtain ⟨⟨item, next⟩, advance, h⟩ := bind_eq_ok h
  have remaining := zip_next_remaining _ _ _ _ (slice_next_remaining inductive.Ctor)
    (slice_next_remaining (alloc.vec.Vec (Option U32))) _ _ _ advance
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨[], [], by simp, by simp, rfl, by simpa only [remaining] using List.Forall₂.nil⟩
  | some pair =>
    rcases pair with ⟨ctor, fieldShapes⟩
    obtain ⟨⟨verdict, checked⟩, call, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok value =>
      rcases value with ⟨minor, fields, recursive⟩
      obtain ⟨newMinors, pushMinor, h⟩ := bind_eq_ok h
      obtain ⟨newArguments, pushArguments, h⟩ := bind_eq_ok h
      obtain ⟨tailMinors, tailArguments, minorEq, argumentEq, lengthEq, certificates⟩ :=
        ih _ _ _ _ _ _ _ h
      obtain ⟨rest, extracted, fieldsCall⟩ := minor_premise_fields call
      refine ⟨minor :: tailMinors, (fields, recursive) :: tailArguments, ?_, ?_, by simpa using lengthEq, ?_⟩
      · simpa only [Levels.vec_push_val pushMinor, List.append_assoc, List.singleton_append] using minorEq
      · simpa only [Levels.vec_push_val pushArguments, List.append_assoc, List.singleton_append] using argumentEq
      · dsimp only at remaining
        rw [remaining]
        exact .cons ⟨before, rest, extracted, fieldsCall⟩ certificates

/-- Successful minor-premise construction, with one field-shape list per constructor, returns exactly one minor and one actual field-extraction certificate per constructor, in the supplied order. -/
theorem minor_premises_arguments {before ctors shapes inds params levels motives minors arguments after}
    (lengths : shapes.val.length = ctors.val.length)
    (h : inductive.minor_premises before ctors shapes inds params levels motives =
      ok (.Ok (minors, arguments), after)) :
    minors.val.length = ctors.val.length ∧ arguments.val.length = ctors.val.length ∧
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val := by
  unfold inductive.minor_premises at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  obtain ⟨addedMinors, addedArguments, minorEq, argumentEq, lengthEq, certificates⟩ :=
    minor_premises_loop_arguments _ _ _ _ _ _ _ _ _ _ _ h
  simp only [alloc.vec.Vec.new] at minorEq argumentEq
  simp only [List.drop_zero] at certificates
  have projected := forall₂_zip_fst (lengths.symm ▸ Nat.le_refl _) certificates
  rw [minorEq, argumentEq]
  exact ⟨lengthEq.trans projected.length_eq.symm, projected.length_eq.symm, by simpa using projected⟩

end Kernel.Proof.Inductive
