import Proof.Inductive.RecursorGenerationMetadata
import Proof.Inductive.GenerationConstructorMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Successful ordinary generation retains the actual constructor-field extractions used by its recursor rules, with one minor and argument vector per constructor. The certificates refer to the original source parents and constructor order. -/
theorem generate_recursor_arguments {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      arguments.val.length = ctors.val.length ∧
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ∀ declaration ∈ decls.val,
        RecursorDeclarationMetadata inds inds.val ctors arguments.deref (Slice.len ctors) declaration := by
  unfold inductive.generate at h
  repeat' first
    | (guard_cursor_call h inductive.recursor_declarations
       obtain ⟨⟨verdict, checked⟩, call, h⟩ := bind_eq_ok h
       cases verdict with
       | Err error =>
         repeat' dependency_step h
         all_goals simp at h
       | Ok result =>
         have certificate := recursor_generation_metadata call
         repeat' dependency_step h
         all_goals first
           | (cases Result.ok_injective h; exact certificate)
           | simp at h)
    | dependency_step h
  all_goals simp at h

end Kernel.Proof.Inductive
