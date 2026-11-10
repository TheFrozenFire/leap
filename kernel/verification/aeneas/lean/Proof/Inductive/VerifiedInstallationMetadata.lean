import Proof.Inductive.SuppliedInstallation
import Proof.Inductive.SuppliedCheckingFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Public supplied-recursor verification preserves reciprocal metadata through its complete checking and replacement sequence. Every replaced declaration is a recursor and retains the checked parent and rule-field links. -/
theorem verify_recs_metadata {before after recs generated names}
    (old : MetadataInvariant before.env)
    (recursors : RecursorDeclarations generated.val)
    (present : ∀ d ∈ generated.val, lookupDecl before.env d.name = ok (some d))
    (h : inductive.verify_recs before recs generated names = ok (.Ok (), after)) :
    MetadataInvariant after.env := by
  obtain ⟨checked, ds, environment, verified, declarations, frame, overrides⟩ := verify_recs_spec h
  obtain ⟨ds', declarations', replacements⟩ := verify_recs_installation h
  have same : ds = ds' := Option.some.inj (declarations.symm.trans declarations')
  subst ds'
  have certificates := supplied_declarations_metadata old present verified.metadata
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using declarations)
  exact replacements.metadata old present recursors (fun d member => (certificates d member).2)
    (fun d member => (certificates d member).1)

/-- The actual public supplied-recursor verifier establishes all installer metadata and structure projection fields from its final declaration image and lookup coherence. -/
theorem verify_recs_installer {before after recs generated names image}
    (old : MetadataInvariant before.env)
    (recursors : RecursorDeclarations generated.val)
    (present : ∀ d ∈ generated.val, lookupDecl before.env d.name = ok (some d))
    (h : inductive.verify_recs before recs generated names = ok (.Ok (), after))
    (reading : EnvironmentReads after.t after.env image)
    (coherent : LookupCoherent after.t after.env image) :
    InstallerInvariant after.t after.env image :=
  metadata_installer_fields (verify_recs_metadata old recursors present h) reading coherent

end Kernel.Proof.Inductive
