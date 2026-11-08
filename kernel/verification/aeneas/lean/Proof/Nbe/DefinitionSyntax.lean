import Proof.Nbe.NeedsBR
import Proof.Nbe.TermMetadataBE
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- A declaration in the evaluator world is the declaration installed at the same environment handle. -/
theorem WorldMatches.declLookup {W names en n di} (world : WorldMatches W names en)
    (declared : W.decl n = some di) :
    ∃ d, lookupDecl en.env n = ok (some d) ∧ DeclInfoReads en.env d di := by
  rcases world.decls n with ⟨d, info, lookup, found, read⟩ | ⟨lookup, absent⟩
  · cases Option.some.inj (found.symm.trans declared)
    exact ⟨d, lookup, read⟩
  · rw [declared] at absent
    cases absent

/-- The installer's declaration reading certifies that definition bodies contain no free locals. -/
theorem NeedsBR.definitionSyntax_of_inv (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBR.DefinitionSyntaxSpec W names := by
  intro self G Δ n di value hints invariant declared kind
  obtain ⟨d, found, info⟩ := invariant.world.declLookup declared
  obtain ⟨ci, read⟩ := invariant.world.installedDecl found
  cases read with
  | decl signature body =>
    rw [← info.kind, kind] at body
    cases body with
    | definition reading => exact invariant.noFree_of_noLocals reading

end Kernel.Proof.Nbe
