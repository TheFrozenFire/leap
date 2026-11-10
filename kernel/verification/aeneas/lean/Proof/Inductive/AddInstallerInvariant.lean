import Proof.Inductive.AddDeclarations
import Proof.Inductive.GeneratedRecursorKinds
import Proof.Inductive.ConstructorPackageMetadata
import Proof.Inductive.VerifiedInstallationMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Source package certificates for successful nested generation establish the public installer's reciprocal metadata through preparation, fresh installation, verified recursor replacement and final validation. The certificate mentions only declarations and their source environment, rather than assuming the resulting metadata invariant. -/
theorem add_metadata_of_package_certificates {before after value}
    (old : MetadataInvariant before.env)
    (certificates : ∀ prepared generatedState inds ctors recnames generated recursive reflexive nested supplied first names,
      inductive.generate_nested prepared inds ctors recnames (.Export supplied) =
        ok (.Ok (generated, recursive, reflexive, nested), generatedState) →
      Slice.index_usize inds 0#usize = ok first →
      names.val = inds.val.map (·.d.name) →
      PackageMetadata prepared.env (generatedDeclarationList inds ctors first names recursive generated))
    (h : inductive.add before value = ok (.Ok (), after)) : MetadataInvariant after.env := by
  obtain ⟨prepared, generatedState, verified, inds, ctors, recnames, supplied, sourceNames,
    generated, recursive, reflexive, nested, used, replacements, generation, verification,
    validation, suppliedDecls, overrides, flags, present, baseline, preparation⟩ := add_installation h
  obtain ⟨first, names, head, namesRead, effect, _⟩ := generate_nested_declarations generation
  have initial : MetadataInvariant prepared.env := by
    have lookup : ∀ index, lookupDecl prepared.env index = lookupDecl before.env index := by
      intro index
      simp only [lookupDecl, baseline]
    intro index declaration found
    apply (old index declaration (lookup index ▸ found)).mono
    intro key declaration found
    rw [lookup]
    exact found
  have installed : MetadataInvariant generatedState.env := effect.metadata initial
    (certificates prepared generatedState inds ctors recnames generated recursive reflexive nested supplied first names
      generation head namesRead)
  have verifiedMetadata := verify_recs_metadata (generated := generated.deref) installed
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using generate_nested_recursor_kinds generation)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using present) verification
  obtain ⟨finalized, validation, same⟩ := validation
  have environmentEq := congrArg parse.Input.env (validate_all_frame validation)
  have lookup : ∀ n, lookupDecl after.env n = lookupDecl verified.env n := by
    intro n; rw [environmentEq]; exact same n
  intro index declaration found
  apply (verifiedMetadata index declaration ((lookup index).symm.trans found)).mono
  intro handle raw stored
  exact (lookup handle).trans stored

/-- Coherent mathematical readings and the generated package's source certificates establish every installer field after public inductive installation, including constructor parents, recursor indices, rule field counts and structure projections. -/
theorem add_installer_of_package_certificates {before after value image}
    (old : MetadataInvariant before.env)
    (certificates : ∀ prepared generatedState inds ctors recnames generated recursive reflexive nested supplied first names,
      inductive.generate_nested prepared inds ctors recnames (.Export supplied) =
        ok (.Ok (generated, recursive, reflexive, nested), generatedState) →
      Slice.index_usize inds 0#usize = ok first →
      names.val = inds.val.map (·.d.name) →
      PackageMetadata prepared.env (generatedDeclarationList inds ctors first names recursive generated))
    (h : inductive.add before value = ok (.Ok (), after))
    (reading : EnvironmentReads after.t after.env image)
    (coherent : LookupCoherent after.t after.env image) : InstallerInvariant after.t after.env image :=
  metadata_installer_fields (add_metadata_of_package_certificates old certificates h) reading coherent

end Kernel.Proof.Inductive
