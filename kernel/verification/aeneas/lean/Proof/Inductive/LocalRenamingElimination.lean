import Proof.Inductive.LocalRenamingConstructor
import Proof.Inductive.Recursor

namespace Kernel.Proof.Inductive

/-- Inverse local renaming recovers all components of an opened constructor. -/
theorem ConstructorView.rename_inverse (rename : Nat ≃ Nat) (view : ConstructorView) :
    (view.rename rename).rename rename.symm = view := by
  have inverse : ∀ expr, renameLocals rename.symm (renameLocals rename expr) = expr := by
    intro expr
    rw [renameLocals_comp, show (rename.symm ∘ rename : Nat → Nat) = id by funext i; simp,
      renameLocals_id]
  cases view
  simp only [ConstructorView.rename, List.map_map, Function.comp_def, Local.rename_inverse, inverse]
  simp

/-- Shared parameter telescopes fixed by a renaming are fixed by its inverse. -/
theorem rename_fixed_inverse {rename : Nat ≃ Nat} {params : List Local}
    (fixed : params.map (Local.rename rename) = params) :
    params.map (Local.rename rename.symm) = params := by
  calc
    params.map (Local.rename rename.symm) = (params.map (Local.rename rename)).map (Local.rename rename.symm) :=
      congrArg (List.map (Local.rename rename.symm)) fixed.symm
    _ = params := rename_context_inverse rename params

/-- Large elimination is reflected as well as preserved by an invertible local renaming and checking transport in both directions. -/
theorem LargeElimination.rename_iff {source target rename block params result views}
    (forward : CheckingRenaming source target rename)
    (backward : CheckingRenaming target source rename.symm)
    (fixedParams : params.map (Local.rename rename) = params) :
    LargeElimination target block params result (views.map (ConstructorView.rename rename)) ↔
      LargeElimination source block params result views := by
  constructor
  · intro large
    have reflected := large.rename backward (rename_fixed_inverse fixedParams)
    simpa [List.map_map, Function.comp_def, ConstructorView.rename_inverse] using reflected
  · exact fun large => large.rename forward fixedParams

/-- Renaming preserves the exact elimination-universe choice, including the branch that rejects large elimination. -/
theorem EliminationScope.rename {source target rename block params result views universes elimination}
    (forward : CheckingRenaming source target rename)
    (backward : CheckingRenaming target source rename.symm)
    (fixedParams : params.map (Local.rename rename) = params)
    (scope : EliminationScope source block params result views universes elimination) :
    EliminationScope target block params result (views.map (ConstructorView.rename rename)) universes elimination := by
  rcases scope with ⟨small, universes, elimination⟩ | ⟨large, extension⟩
  · exact .inl ⟨fun forbidden => small ((LargeElimination.rename_iff forward backward fixedParams).mp forbidden),
      universes, elimination⟩
  · exact .inr ⟨large.rename forward fixedParams, extension⟩

end Kernel.Proof.Inductive
