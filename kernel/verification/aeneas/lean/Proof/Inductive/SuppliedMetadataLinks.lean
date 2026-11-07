import Proof.Inductive.SuppliedSignatureMetadata
import Proof.Inductive.MetadataReplacement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Checked source recursor metadata gives the supplied declaration the generated recursor's reciprocal metadata links, including the generated parent and every rule's constructor field count. -/
theorem SuppliedMetadataAgrees.links {actual expected names environment}
    (agreement : SuppliedMetadataAgrees actual expected names)
    (generated : MetadataGood environment expected.name expected) :
    MetadataGood environment (suppliedDeclaration actual.d expected).name
      (suppliedDeclaration actual.d expected) := by
  obtain ⟨_, _, _, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
    actualKind, expectedKind, rules⟩ := agreement
  simp only [MetadataGood, MetadataLinks, expectedKind] at generated
  simp only [MetadataGood, suppliedDeclaration, actualKind, expectedKind, MetadataLinks]
  refine ⟨generated.1, ?_⟩
  intro rule member
  obtain ⟨index, hi, equal⟩ := List.getElem_of_mem member
  subst rule
  have hi' : index < er.val.length := by rw [← rules.length_eq]; exact hi
  have matched := (List.forall₂_iff_get.mp rules).2 index hi hi'
  obtain ⟨ctor, ctorParent, ctorParams, present, kind⟩ :=
    generated.2 er.val[index] (List.mem_of_getElem rfl)
  exact ⟨ctor, ctorParent, ctorParams, matched.1 ▸ present, matched.2 ▸ kind⟩

end Kernel.Proof.Inductive
