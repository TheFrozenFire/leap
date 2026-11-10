import Proof.Inductive.Metadata
import Proof.Inductive.DeclareInductives
import Proof.Inductive.DeclareConstructors
import Proof.Inductive.DeclarationEffects

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Exact ordered constructor lists and source parent membership certify the reciprocal metadata of the type-former and constructor installation phases. -/
theorem constructor_package_metadata (before : env.Environment)
    (inds : List inductive.Ind) (ctors : List inductive.Ctor)
    (np : Usize) (names : alloc.vec.Vec U32) (recursive : Bool)
    (lists : ∀ i ∈ inds,
      i.ctors.val = (ctors.filter (fun c => c.induct == i.d.name)).map (·.d.name))
    (parents : ∀ c ∈ ctors, ∃ i ∈ inds, i.d.name = c.induct) :
    PackageMetadata before
      (inds.map (formerDeclaration np names recursive) ++ ctors.map (constructorDeclaration np)) := by
  intro declaration member
  rcases List.mem_append.mp member with former | ctor
  · obtain ⟨i, iMember, rfl⟩ := List.mem_map.mp former
    simp only [MetadataLinks, formerDeclaration]
    intro cn ctorMember
    rw [lists i iMember] at ctorMember
    obtain ⟨c, inFilter, nameEq⟩ := List.mem_map.mp ctorMember
    obtain ⟨inCtors, parentEq⟩ := List.mem_filter.mp inFilter
    have parentEq : c.induct = i.d.name := by simpa using parentEq
    refine ⟨constructorDeclaration np c, c.fields, .inr ⟨?_, ?_⟩, ?_⟩
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, inCtors, rfl⟩)
    · exact nameEq
    · simp only [constructorDeclaration, parentEq]
  · obtain ⟨c, cMember, rfl⟩ := List.mem_map.mp ctor
    obtain ⟨i, inInds, parentEq⟩ := parents c cMember
    simp only [MetadataLinks, constructorDeclaration]
    refine ⟨formerDeclaration np names recursive i, i.indices, i.ctors, recursive, i.reflexive, i.nested, names,
      .inr ⟨?_, ?_⟩, rfl, ?_⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, inInds, rfl⟩)
    · exact parentEq
    · rw [lists i inInds]
      exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨cMember, by simp [parentEq]⟩, rfl⟩

/-- An exact declaration effect turns a package certificate into the final environment's metadata invariant, even when term or name allocation separates its insertion phases. -/
theorem DeclarationAdditions.metadata {before after declarations}
    (effect : DeclarationAdditions before after declarations)
    (old : MetadataInvariant before) (package : PackageMetadata before declarations) :
    MetadataInvariant after := by
  apply metadata_extend old effect.retains
  intro id declaration found
  rcases effect.coverage id declaration found with previous | ⟨member, nameEq⟩
  · exact .inl previous
  · right
    rw [← nameEq]
    apply (package declaration member).mono
    intro n d present
    rcases present with previous | ⟨member, nameEq⟩
    · exact effect.retains n d previous
    · rw [← nameEq]
      exact effect.present d member

/-- Exact installation effects and reciprocal package certificates establish the complete installer invariant once the final declarations have coherent mathematical readings. -/
theorem DeclarationAdditions.installerInvariant {before after declarations terms image}
    (effect : DeclarationAdditions before after declarations)
    (old : MetadataInvariant before) (package : PackageMetadata before declarations)
    (reading : EnvironmentReads terms after image) (coherent : LookupCoherent terms after image) :
    InstallerInvariant terms after image :=
  metadata_installer_fields (effect.metadata old package) reading coherent

end Kernel.Proof.Inductive
