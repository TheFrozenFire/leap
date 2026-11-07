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

/-- An actual unfixed-field witness retains its inferred type and negative proposition classification and failed syntactic membership test after renaming. -/
theorem UnfixedDataField.rename {source target rename params view}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (unfixed : UnfixedDataField source params view) :
    UnfixedDataField target params (view.rename rename) := by
  obtain ⟨field, member, type, typed, classification, absent⟩ := unfixed
  refine ⟨field.rename rename, List.mem_map.mpr ⟨field, member, rfl⟩, renameLocals rename type, ?_, ?_, ?_⟩
  · simpa only [List.map_append, fixedParams, ConstructorView.rename, Local.rename_expr]
      using transport.typing typed
  · simpa only [List.map_append, fixedParams, ConstructorView.rename]
      using transport.isProp classification
  · change renameLocals rename field.expr ∉ (renameLocals rename view.result).getAppArgs
    rw [rename_getAppArgs]
    intro present
    obtain ⟨original, oldMember, equal⟩ := List.mem_map.mp present
    exact absent ((renameLocals_injective rename equal) ▸ oldMember)

/-- Restricted elimination transports the actual field-classification witness without reflecting any checking relation. -/
theorem RestrictedElimination.rename {source target rename block params result views}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (restricted : RestrictedElimination source block params result views) :
    RestrictedElimination target block params result (views.map (ConstructorView.rename rename)) := by
  obtain ⟨nonpositive, cases⟩ := restricted
  refine ⟨nonpositive, ?_⟩
  rcases cases with multiple | many | ⟨ctor, view, constructors, views, unfixed⟩
  · exact .inl multiple
  · exact .inr (.inl many)
  · exact .inr (.inr ⟨ctor, view.rename rename, constructors, by simp only [views, List.map_singleton],
      unfixed.rename transport fixedParams⟩)

/-- Renaming preserves the exact elimination-universe choice, with the actual restricted or large-elimination witnesses. -/
theorem EliminationScope.rename {source target rename block params result views universes elimination}
    (forward : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (scope : EliminationScope source block params result views universes elimination) :
    EliminationScope target block params result (views.map (ConstructorView.rename rename)) universes elimination := by
  rcases scope with ⟨small, universes, elimination⟩ | ⟨large, extension⟩
  · exact .inl ⟨small.rename forward fixedParams, universes, elimination⟩
  · exact .inr ⟨large.rename forward fixedParams, extension⟩

end Kernel.Proof.Inductive
