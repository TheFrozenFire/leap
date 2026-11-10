import Proof.Inductive.GenerateInstallation
import Proof.Inductive.GenerationRecursorMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Ordinary generation returns only recursors, with the kind recorded by its declaration builder. -/
theorem generate_recursor_kinds {before after inds ctors recnames declarations recursive reflexive}
    (call : inductive.generate before inds ctors recnames = ok (.Ok (declarations, recursive, reflexive), after)) :
    RecursorDeclarations declarations.val := by
  obtain ⟨k, params, arguments, guard, count, extracted, metadata⟩ := generate_recursor_arguments call
  intro declaration member
  obtain ⟨first, parent, rules, head, belongs, kind, rest⟩ := metadata declaration member
  exact ⟨_, _, _, _, _, _, _, kind⟩

/-- Both ordinary generation and restored nested generation return only checked recursor declarations. -/
theorem generate_nested_recursor_kinds {before after inds ctors recnames declarations recursive reflexive nestedCount records}
    (call : inductive.generate_nested before inds ctors recnames records = ok (.Ok (declarations, recursive, reflexive, nestedCount), after)) :
    RecursorDeclarations declarations.val := by
  rcases generate_nested_installation call with ⟨expanded, baseline, ordinary⟩ | nested
  · exact generate_recursor_kinds ordinary
  · obtain ⟨nested, naming, prepared, temporary, restored, auxiliaryNames, recmap,
      auxiliaryDecls, saved, first, names, namingCall, generation, restoration,
      snapshot, baseline, head, namesEq, trace, originalTypes, recursors, _⟩ := nested
    exact recursors

end Kernel.Proof.Inductive
