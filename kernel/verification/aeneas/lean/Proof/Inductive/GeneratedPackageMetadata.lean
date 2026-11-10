import Proof.Inductive.ConstructorPackageMetadata
import Proof.Inductive.RecursorDeclarationMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Source constructor certificates and the declaration builder's exact rule metadata certify a complete mutual package. The opened fields agree with the declared counts before the package is installed. -/
theorem generated_package_metadata {before inds ctors arguments first names recursive minors k declarations}
    (head : Slice.index_usize inds 0#usize = ok first)
    (lists : ∀ i ∈ inds.val,
      i.ctors.val = (ctors.val.filter (fun c => c.induct == i.d.name)).map (·.d.name))
    (parents : ∀ c ∈ ctors.val, ∃ i ∈ inds.val, i.d.name = c.induct)
    (fields : ∀ entry ∈ ctors.val.zip arguments.val, entry.2.1.val.length = entry.1.fields.val)
    (recursors : ∀ declaration ∈ declarations,
      RecursorDeclarationMetadata inds inds.val ctors arguments minors k declaration) :
    PackageMetadata before
      ((inds.val.map (formerDeclaration first.params names recursive) ++
        ctors.val.map (constructorDeclaration first.params)) ++ declarations) := by
  have baseCertificate := constructor_package_metadata before inds.val ctors.val first.params names recursive lists parents
  intro declaration member
  rcases List.mem_append.mp member with original | generated
  · apply (baseCertificate declaration original).mono
    intro n d present
    rcases present with old | ⟨member, nameEq⟩
    · exact .inl old
    · exact .inr ⟨List.mem_append_left _ member, nameEq⟩
  · obtain ⟨first', parent, rules, head', parentMember, kind, _, _, order⟩ := recursors declaration generated
    have firstEq : first' = first := Result.ok_injective (head'.symm.trans head)
    subst first'
    simp only [MetadataLinks, kind]
    constructor
    · exact ⟨formerDeclaration first.params names recursive parent, parent.ctors, recursive, parent.reflexive, parent.nested, names,
        .inr ⟨List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨parent, parentMember, rfl⟩)), rfl⟩, rfl⟩
    · intro rule ruleMember
      have selected : (rule.ctor, rule.nfields.val) ∈
          ((ctors.val.zip arguments.val).filter (fun entry => entry.1.induct == parent.d.name)).map
            (fun entry => (entry.1.d.name, entry.2.1.val.length)) := by
        rw [← order]
        exact List.mem_map.mpr ⟨rule, ruleMember, rfl⟩
      obtain ⟨⟨ctor, opened⟩, member, equal⟩ := List.mem_map.mp selected
      have zipped := (List.mem_filter.mp member).1
      have owner : ctor.induct = parent.d.name := by simpa using (List.mem_filter.mp member).2
      have ctorMember := (List.of_mem_zip zipped).1
      have ctorName : ctor.d.name = rule.ctor := congrArg Prod.fst equal
      have count : ctor.fields = rule.nfields := UScalar.eq_of_val_eq
        ((fields (ctor, opened) zipped).symm.trans (congrArg Prod.snd equal))
      refine ⟨constructorDeclaration first.params ctor, first.params,
        .inr ⟨List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨ctor, ctorMember, rfl⟩)), ctorName⟩, ?_⟩
      simp only [constructorDeclaration, count, owner]

end Kernel.Proof.Inductive
