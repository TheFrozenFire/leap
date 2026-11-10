import Proof.Inductive.GenerateNestedInstallation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Successful ordinary generation installs every returned recursor with its complete declaration data, retaining all original declaration bindings. -/
theorem generate_recursors_installed {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∀ declaration ∈ decls.val, lookupDecl after.env declaration.name = ok (some declaration) := by
  obtain ⟨_, _, _, _, effect, _⟩ := generate_declarations h
  intro declaration member
  exact effect.present declaration (List.mem_append_right _ member)

/-- Successful nested generation installs every returned restored recursor, through either ordinary generation or rollback and reinstallation. -/
theorem generate_nested_recursors_installed {before after inds ctors recnames decls recursive reflexive nestedCount records}
    (h : inductive.generate_nested before inds ctors recnames records = ok (.Ok (decls, recursive, reflexive, nestedCount), after)) :
    ∀ declaration ∈ decls.val, lookupDecl after.env declaration.name = ok (some declaration) := by
  obtain ⟨_, _, _, _, effect, _⟩ := generate_nested_declarations h
  intro declaration member
  exact effect.present declaration (List.mem_append_right _ member)

end Kernel.Proof.Inductive
