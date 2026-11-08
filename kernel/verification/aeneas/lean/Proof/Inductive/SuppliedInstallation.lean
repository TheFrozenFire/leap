import Proof.Inductive.SuppliedMetadataLinks
import Proof.Inductive.VerifySupplied

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Source declarations selected by successful metadata checks have reciprocal metadata in the generated environment and replace only recursors. The first-match witness is shared by checking and installation. -/
theorem supplied_declarations_metadata {environment generated actuals ds names}
    (old : MetadataInvariant environment)
    (present : ∀ d ∈ generated, lookupDecl environment d.name = ok (some d))
    (checked : ∀ actual ∈ actuals, ∃ expected ∈ generated,
      generated.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names)
    (declarations : suppliedDeclarations generated actuals = some ds) :
    ∀ d ∈ ds, MetadataGood environment d.name d ∧ ∃ previous,
      lookupDecl environment d.name = ok (some previous) ∧ ¬ MetadataTarget previous := by
  induction actuals generalizing ds with
  | nil =>
    simp only [suppliedDeclarations, Option.some.injEq] at declarations
    subst ds
    simp
  | cons actual rest ih =>
    obtain ⟨expected, member, found, agreement⟩ := checked actual (by simp)
    cases tail : suppliedDeclarations generated rest with
    | none => simp [suppliedDeclarations, found, tail] at declarations
    | some remaining =>
      simp only [suppliedDeclarations, found, tail] at declarations
      have dsEq : suppliedDeclaration actual.d expected :: remaining = ds := Option.some.inj declarations
      subst ds
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · have good := agreement.links (old _ _ (present expected member))
        obtain ⟨_, _, nameEq, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
          actualKind, expectedKind, _⟩ := agreement
        refine ⟨good, expected, ?_, ?_⟩
        · simpa only [suppliedDeclaration, ← nameEq] using present expected member
        · simp [MetadataTarget, expectedKind]
      · apply ih (fun source hs => checked source (by simp [hs])) tail d hd

/-- Installing verified source recursors preserves all reciprocal installer metadata. Their signatures and rule bodies are retained by the exact replacement trace. -/
theorem declare_verified_supplied_metadata {before after recs generated names checkedFrom}
    (old : MetadataInvariant before.env)
    (present : ∀ d ∈ generated.val, lookupDecl before.env d.name = ok (some d))
    (verified : SuppliedVerifications generated names checkedFrom recs.val before)
    (installed : inductive.declare_supplied before recs generated = ok after) :
    MetadataInvariant after.env := by
  obtain ⟨ds, environment, declarations, frame, overrides⟩ := declare_supplied_spec installed
  have certificates := supplied_declarations_metadata old present verified.metadata declarations
  rw [frame]
  exact overrides_metadata overrides old (fun d member => (certificates d member).2)
    (fun d member => (certificates d member).1)

/-- Verified source replacement establishes all evaluator installer metadata and structure projection obligations from the final declaration reading and lookup coherence. -/
theorem declare_verified_supplied_installer {before after recs generated names checkedFrom image}
    (old : MetadataInvariant before.env)
    (present : ∀ d ∈ generated.val, lookupDecl before.env d.name = ok (some d))
    (verified : SuppliedVerifications generated names checkedFrom recs.val before)
    (installed : inductive.declare_supplied before recs generated = ok after)
    (reading : EnvironmentReads after.t after.env image)
    (coherent : LookupCoherent after.t after.env image) : InstallerInvariant after.t after.env image :=
  metadata_installer_fields (declare_verified_supplied_metadata old present verified installed) reading coherent

end Kernel.Proof.Inductive
