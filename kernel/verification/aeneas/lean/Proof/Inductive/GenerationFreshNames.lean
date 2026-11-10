import Proof.Inductive.GenerateNestedInstallation
import Proof.Levels.Declarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Canonical structural name readings transport the fresh installation certificate's distinct names into mathematical syntax. -/
theorem DeclarationAdditions.names_reading_nodup {before after declarations names}
    (effect : DeclarationAdditions before after declarations)
    (canonical : Levels.NamesInjective after.name_keys)
    (readings : List.Forall₂ (CNameReads after) (declarations.map env.Decl.name) names) :
    names.Nodup :=
  (show Levels.ParamsRead after.name_keys (declarations.map env.Decl.name) names from readings).nodup
    canonical effect.unique

/-- Successful ordinary generation gives the original type formers, constructors and generated recursors pairwise distinct declaration names. -/
theorem generate_names_nodup {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ((inds.val.map (·.d.name) ++ ctors.val.map (·.d.name)) ++ decls.val.map env.Decl.name).Nodup := by
  obtain ⟨first, names, _, _, effect, _⟩ := generate_declarations h
  simpa only [List.map_append, List.map_map, Function.comp_def, formerDeclaration, constructorDeclaration]
    using effect.unique

/-- Nested restoration and rollback retain distinct names for the original declaration prefix and all installed restored recursors. Temporary auxiliary declarations contribute no names to this list. -/
theorem generate_nested_names_nodup {before after inds ctors recnames decls recursive reflexive nestedCount records}
    (h : inductive.generate_nested before inds ctors recnames records = ok (.Ok (decls, recursive, reflexive, nestedCount), after)) :
    ((inds.val.map (·.d.name) ++ ctors.val.map (·.d.name)) ++ decls.val.map env.Decl.name).Nodup := by
  obtain ⟨first, names, _, _, effect, _⟩ := generate_nested_declarations h
  simpa only [List.map_append, List.map_map, Function.comp_def, formerDeclaration, constructorDeclaration]
    using effect.unique

end Kernel.Proof.Inductive
