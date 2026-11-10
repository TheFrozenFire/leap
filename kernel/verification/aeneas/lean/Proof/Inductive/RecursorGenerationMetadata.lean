import Proof.Inductive.MinorArgumentMetadata
import Proof.Inductive.RecursorDeclarationMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The complete recursor-generation entry point certifies its original parent metadata, one minor per constructor, and the exact ordered opened-field vectors used by its computation rules. Each field vector is witnessed by the actual constructor-field extraction in minor-premise construction. -/
theorem recursor_generation_metadata {before after inds ctors shapes recnames recps levels k elim declarations}
    (lengths : shapes.val.length = ctors.val.length)
    (h : inductive.recursor_declarations before inds ctors shapes recnames recps levels k elim =
      ok (.Ok declarations, after)) :
    ∃ (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      arguments.val.length = ctors.val.length ∧
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ∀ declaration ∈ declarations.val,
        RecursorDeclarationMetadata inds inds.val ctors arguments.deref (Slice.len ctors) k declaration := by
  unfold inductive.recursor_declarations at h
  iterate 2
    obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨parameters, checked⟩, _, h⟩ := bind_eq_ok h
  cases parameters with
  | Err error => simp at h
  | Ok params =>
    obtain ⟨⟨infos, checked'⟩, _, h⟩ := bind_eq_ok h
    cases infos with
    | Err error => simp at h
    | Ok infos =>
      iterate 3
        obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨premises, checked''⟩, premisesCall, h⟩ := bind_eq_ok h
      cases premises with
      | Err error => simp at h
      | Ok premises =>
        rcases premises with ⟨minors, arguments⟩
        obtain ⟨⟨result, completed⟩, declarationsCall, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨minorCount, argumentCount, extracted⟩ := minor_premises_arguments lengths premisesCall
        have count : Slice.len minors.deref = Slice.len ctors := by
          apply UScalar.eq_of_val_eq
          simpa only [Slice.len_val, Slice.length, alloc.vec.Vec.deref, Slice.from_val] using minorCount
        refine ⟨params.deref, arguments, argumentCount, extracted, ?_⟩
        intro declaration member
        simpa only [count] using recursor_declarations_metadata declarationsCall declaration member

end Kernel.Proof.Inductive
