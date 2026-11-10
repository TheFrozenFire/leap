import Proof.Inductive.Replace
import Proof.Inductive.IteratorRemaining
import Proof.Inductive.MetadataComparison

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The complete type-former declaration installed with the kernel's computed block metadata. -/
def computedFormerDeclaration (i : inductive.Ind) (recursive reflexive : Bool)
    (nested : Usize) : env.Decl :=
  { i.d with
    kind := .Inductive i.params i.indices i.ctors recursive reflexive nested i.all
    identity := some (.Inductive i.params i.indices i.ctors i.all nested recursive reflexive i.d.unsafe_) }

/-- Reinstalling metadata that already agrees with the stored type formers preserves every operational declaration lookup. -/
theorem install_inductive_metadata_loop_lookup (recursive reflexive : Bool) (nested : Usize) :
    ∀ iter before after,
      inductive.install_inductive_metadata_loop iter before recursive reflexive nested = ok after →
      (∀ i ∈ iter.slice.val.drop iter.i,
        lookupDecl before.env i.d.name = ok (some (computedFormerDeclaration i recursive reflexive nested))) →
      ∀ n, lookupDecl after.env n = lookupDecl before.env n := by
  partial_induct inductive.install_inductive_metadata_loop
  intro rec ih iter before after call present
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ind _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    exact fun _ => rfl
  | some i =>
    dsimp only at remaining
    dsimp! only at call
    obtain ⟨copied, clone, call⟩ := bind_eq_ok call
    have same := Reader.declaration_clone_result clone
    subst copied
    obtain ⟨ctors, clonedCtors, call⟩ := bind_eq_ok call
    have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) clonedCtors
    subst ctors
    obtain ⟨members, clonedMembers, call⟩ := bind_eq_ok call
    have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) clonedMembers
    subst members
    simp only [alloc.sync.Arc.new, lift, bind_ok] at call
    obtain ⟨middle, replacement, call⟩ := bind_eq_ok call
    obtain ⟨updated, effect, frame⟩ := replace_spec replacement
    have stored := present i (by rw [remaining]; exact List.mem_cons_self)
    have unchanged : ∀ n, lookupDecl middle.env n = lookupDecl before.env n := by
      intro n
      rw [frame]
      rw [effect]
      split
      · next same => subst n; exact stored.symm
      · rfl
    have rest := ih _ _ _ call (fun i member => by
      rw [unchanged]
      exact present i (by rw [remaining]; exact List.mem_cons_of_mem _ member))
    exact fun n => (rest n).trans (unchanged n)

/-- Metadata installation preserves lookup when the checked export and computed metadata agree. -/
theorem install_inductive_metadata_lookup {before after inds recursive reflexive nested}
    (call : inductive.install_inductive_metadata before inds recursive reflexive nested = ok after)
    (present : ∀ i ∈ inds.val,
      lookupDecl before.env i.d.name = ok (some (computedFormerDeclaration i recursive reflexive nested))) :
    ∀ n, lookupDecl after.env n = lookupDecl before.env n := by
  unfold inductive.install_inductive_metadata at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter, bind_ok] at call
  exact install_inductive_metadata_loop_lookup recursive reflexive nested _ _ _ call
    (by simpa only [List.drop_zero] using present)

/-- The checked mutual metadata identifies every member's common parameter count and ordered group. -/
theorem check_ind_metadata_loop_spec (ps names : Slice U32) (np : Usize) :
    ∀ iter, inductive.check_ind_metadata_loop ps names iter np = ok (.Ok ()) →
      ∀ i ∈ iter.slice.val.drop iter.i, i.params = np ∧ i.all.val = names.val ∧ i.d.params.val = ps.val := by
  partial_induct inductive.check_ind_metadata_loop
  intro rec ih iter call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ind _ _ _ step
  cases item with
  | none => simpa only [remaining] using (fun i (h : i ∈ ([] : List inductive.Ind)) => False.elim (List.not_mem_nil h))
  | some i =>
    dsimp only at remaining
    dsimp! only at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      simp at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        simp at call
      · rename_i equalParams
        have params : i.params = np := UScalar.eq_of_val_eq (by simpa using equalParams)
        obtain ⟨sameParams, paramsComparison, call⟩ := bind_eq_ok call
        cases sameParams with
        | true => obtain ⟨_, _, call⟩ := bind_eq_ok call; simp at call
        | false =>
          try dsimp! only at call
          obtain ⟨sameNames, comparison, call⟩ := bind_eq_ok call
          cases sameNames with
          | true => obtain ⟨_, _, call⟩ := bind_eq_ok call; simp at call
          | false =>
            try dsimp! only at call
            have namesEq := recursor_group_eq comparison
            have universesEq := recursor_group_eq paramsComparison
            have rest := ih _ call
            intro former member
            rw [remaining] at member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨params, namesEq, universesEq⟩
            · exact rest former member

/-- Every member of an accepted block shares its header's parameter count, ordered group and universe parameters. -/
theorem check_ind_metadata_spec {inds np ps names}
    (call : inductive.check_ind_metadata inds np ps names = ok (.Ok ())) :
    ∀ i ∈ inds.val, i.params = np ∧ i.all.val = names.val ∧ i.d.params.val = ps.val := by
  unfold inductive.check_ind_metadata at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ind_metadata_loop_spec ps names np _ call


/-- The checked constructor metadata gives every remaining constructor the block's universe parameters and parameter count. -/
theorem check_ctor_params_loop_spec (ps names levels : Slice U32) (input : parse.Input) (np : Usize) :
    ∀ iter seen, inductive.check_ctor_params_loop ps names levels iter input np seen = ok (.Ok ()) →
      ∀ c ∈ iter.slice.val.drop iter.i, c.d.params.val = ps.val ∧ c.params = np := by
  partial_induct inductive.check_ctor_params_loop
  intro rec ih iter seen call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none => simpa only [remaining] using (fun c (h : c ∈ ([] : List inductive.Ctor)) => False.elim (List.not_mem_nil h))
  | some c =>
    dsimp only at remaining
    dsimp! only at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      simp at call
    · obtain ⟨sameParams, paramsComparison, call⟩ := bind_eq_ok call
      cases sameParams with
      | true => obtain ⟨_, _, call⟩ := bind_eq_ok call; simp at call
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          simp at call
        · rename_i equalParams
          have params : c.params = np := UScalar.eq_of_val_eq (by simpa using equalParams)
          have universesEq := recursor_group_eq paramsComparison
          obtain ⟨⟨verdict, seen'⟩, _, call⟩ := bind_eq_ok call
          cases verdict with
          | Err error => simp at call
          | Ok _ =>
            have rest := ih _ _ call
            intro ctor member
            rw [remaining] at member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨universesEq, params⟩
            · exact rest ctor member

/-- Every constructor of an accepted block has the block's universe parameters and parameter count. -/
theorem check_ctor_params_spec {input ctors ps np names levels}
    (call : inductive.check_ctor_params input ctors ps np names levels = ok (.Ok ())) :
    ∀ c ∈ ctors.val, c.d.params.val = ps.val ∧ c.params = np := by
  unfold inductive.check_ctor_params at call
  obtain ⟨seen, _, call⟩ := bind_eq_ok call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ctor_params_loop_spec ps names levels input np _ seen call

end Kernel.Proof.Inductive
