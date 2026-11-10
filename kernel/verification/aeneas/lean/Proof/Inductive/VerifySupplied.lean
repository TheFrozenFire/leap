import Proof.Inductive.SuppliedSignatureMetadata
import Proof.Inductive.OmittedRecursors

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Ordered successful checking calls for supplied recursors, before their declarations replace generated declarations. -/
inductive SuppliedVerifications (generated : Slice env.Decl) (names : Slice U32) :
    parse.Input → List inductive.Rec → parse.Input → Prop
  | nil {input} : SuppliedVerifications generated names input [] input
  | cons {before middle after actual rest} :
      inductive.verify_rec before actual generated names = ok (.Ok (), middle) →
      SuppliedVerifications generated names middle rest after →
      SuppliedVerifications generated names before (actual :: rest) after

/-- Every declaration in a successful verification sequence satisfies the generated recursor's complete metadata guards. -/
theorem SuppliedVerifications.metadata {generated names before after recs}
    (h : SuppliedVerifications generated names before recs after) :
    ∀ actual ∈ recs, ∃ expected ∈ generated.val,
      generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names.val := by
  induction h with
  | nil => simp
  | cons checked _ ih =>
    intro actual member
    rcases List.mem_cons.mp member with rfl | member
    · exact verify_rec_metadata checked
    · exact ih actual member

/-- The verification loop either checks every remaining supplied recursor in order or returns a Rust error. -/
theorem verify_recs_loop_spec (generated : Slice env.Decl) (names : Slice U32) :
    ∀ iter before out,
      inductive.verify_recs_loop0 generated names iter before = ok out →
      match out with
      | .inl after => SuppliedVerifications generated names before (iter.slice.val.drop iter.i) after
      | .inr (result, _) => result ≠ .Ok () := by
  partial_induct inductive.verify_recs_loop0
  intro rec ih iter before out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Rec _ _ _ hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    dsimp only at remaining ⊢
    rw [remaining]
    exact .nil
  | some actual =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨result, middle⟩, checked, h⟩ := bind_eq_ok h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases result with
    | Err error =>
      cases Result.ok_injective h
      simp
    | Ok unit =>
      cases unit
      have tail := ih _ _ _ h
      cases out with
      | inl after =>
        dsimp only at remaining ⊢
        rw [remaining]
        exact .cons checked tail
      | inr result => exact tail

/-- Successful public verification checks every supplied recursor before installing exactly the source declarations with generated parent names; all other parser fields retain their checked values. -/
theorem verify_recs_spec {input after recs generated names}
    (h : inductive.verify_recs input recs generated names = ok (.Ok (), after)) :
    ∃ checked ds environment,
      SuppliedVerifications generated names input recs.val checked ∧
      suppliedDeclarations generated.val recs.val = some ds ∧
      after = {checked with env := environment} ∧ PrunedOverrides checked.env environment ds generated.val := by
  unfold inductive.verify_recs at h
  obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
  cases Result.ok_injective iteration
  obtain ⟨mapped, mapping, h⟩ := bind_eq_ok h
  cases Result.ok_injective mapping
  obtain ⟨filtered, filtering, h⟩ := bind_eq_ok h
  cases Result.ok_injective filtering
  obtain ⟨omitted, collection, h⟩ := bind_eq_ok h
  have omittedSources := omitted_names_sources collection
  obtain ⟨guard, hg, h⟩ := bind_eq_ok h
  cases guard with
  | Err error => simp at h
  | Ok unit =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
    obtain ⟨out, loop, h⟩ := bind_eq_ok h
    have checked := verify_recs_loop_spec generated names _ _ _ loop
    cases out with
    | inr result =>
      cases Result.ok_injective h
      exact (checked rfl).elim
    | inl middle =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨final, install, h⟩ := bind_eq_ok h
      obtain ⟨⟨borrowed, back⟩, copying, h⟩ := bind_eq_ok h
      obtain ⟨contents, commit⟩ := Terms.copy_on_write_overlay U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash Terms.u32_eq_spec core.clone.CloneU32
        (core.clone.CloneArc env.Decl) (fun _ => rfl) (fun _ => rfl) copying
      obtain ⟨iterator, iteration, h⟩ := bind_eq_ok h
      cases Result.ok_injective iteration
      obtain ⟨remaining, removal, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨ds, environment, declarations, frame, overrides⟩ := declare_supplied_spec install
      refine ⟨middle, ds, {final.env with decls := back remaining}, by simpa using checked,
        declarations, ?_, environment, omitted.val, overrides, ?_, omittedSources⟩
      · rw [frame]
      · intro handle
        rw [commit]
        have removed := verify_recs_removal_spec _ _ _ removal handle
        change storage.Map.get _ _ _ _ _ _ _ remaining handle = _
        rw [List.drop_zero] at removed
        change storage.Map.get _ _ _ _ _ _ _ remaining handle = _ at removed
        rw [removed]
        congr 1
        unfold Spec.lookupDecl
        change storage.Map.get _ _ _ _ _ _ _ borrowed handle = _
        rw [contents, frame]

end Kernel.Proof.Inductive
