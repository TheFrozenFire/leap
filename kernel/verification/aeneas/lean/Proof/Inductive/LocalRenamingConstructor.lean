import Proof.Inductive.LocalRenamingTelescope
import Proof.Inductive.Block

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- An opened constructor view transforms its dependent fields, result and indices through one common local renaming. -/
def ConstructorView.rename (rename : Nat → Nat) (view : ConstructorView) : ConstructorView :=
  ⟨view.fields.map (Local.rename rename), view.indices.map (renameLocals rename), renameLocals rename view.result⟩

/-- Fixing the shared parameter telescope fixes all its argument expressions. -/
theorem rename_fixed_arguments {rename : Nat → Nat} {params : List Local}
    (fixed : params.map (Local.rename rename) = params) :
    (arguments params).map (renameLocals rename) = arguments params := by
  rw [← rename_arguments, fixed]

/-- The complete constructor judgment transports to generation's local levels while closed source signatures and shared parameters remain fixed. Strict positivity and universe checks are retained for every dependent field prefix. -/
theorem ConstructorChecked.rename {source target rename block params result ctor view}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (fixedType : renameLocals rename ctor.signature.type = ctor.signature.type)
    (checked : ConstructorChecked source block params result ctor view) :
    ConstructorChecked target block params result ctor (view.rename rename) := by
  obtain ⟨typing, uniform, opening, count, family, fields⟩ := checked
  refine ⟨?_, uniform, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, typed⟩ := typing
    exact ⟨u, by simpa only [List.map_nil, fixedType, renameLocals] using transport.typing typed⟩
  · obtain ⟨tail, paramsOpened, fieldsOpened⟩ := opening
    refine ⟨renameLocals rename tail, ?_, ?_⟩
    · simpa only [List.map_nil, fixedType, fixedParams] using paramsOpened.rename transport
    · simpa only [fixedParams, ConstructorView.rename] using fieldsOpened.rename transport
  · simpa only [ConstructorView.rename, List.length_map] using count
  · simpa only [rename_fixed_arguments fixedParams, ConstructorView.rename] using family.rename rename
  · intro position field entry
    change (view.fields.map (Local.rename rename))[position]? = some field at entry
    rw [List.getElem?_map] at entry
    obtain ⟨original, originalEntry, fieldEq⟩ := Option.map_eq_some_iff.mp entry
    subst field
    obtain ⟨positive, u, typed, bound⟩ := fields position original originalEntry
    refine ⟨?_, u, ?_, bound⟩
    · simpa only [List.map_append, fixedParams, List.map_take, ConstructorView.rename,
        rename_fixed_arguments fixedParams, Local.rename] using positive.rename transport
    · simpa only [List.map_append, fixedParams, List.map_take, ConstructorView.rename,
        Local.rename, renameLocals] using transport.typing typed

/-- Every data field fixed by a result argument stays fixed after renaming the constructor's opened locals. Proposition fields retain their actual inferred type and classification witness. -/
theorem FieldsFixed.rename {source target rename params view}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (fixed : FieldsFixed source params view) :
    FieldsFixed target params (view.rename rename) := by
  intro field member
  obtain ⟨original, originalMember, fieldEq⟩ := List.mem_map.mp member
  subst field
  rcases fixed original originalMember with proposition | argument
  · left
    obtain ⟨type, typing, classification⟩ := proposition
    refine ⟨renameLocals rename type, ?_, ?_⟩
    · simpa only [List.map_append, fixedParams, ConstructorView.rename, Local.rename_expr]
        using transport.typing typing
    · simpa only [List.map_append, fixedParams, ConstructorView.rename]
        using transport.isProp classification
  · right
    have renamed : renameLocals rename original.expr ∈
        view.result.getAppArgs.map (renameLocals rename) := List.mem_map.mpr ⟨original.expr, argument, rfl⟩
    simpa only [ConstructorView.rename, Local.rename_expr, rename_getAppArgs] using renamed

/-- Large elimination transports through a change of constructor-field local levels. Block counts, universes and shared parameters retain their source interpretation. -/
theorem LargeElimination.rename {source target rename block params result views}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (large : LargeElimination source block params result views) :
    LargeElimination target block params result (views.map (ConstructorView.rename rename)) := by
  rcases large with positive | ⟨singleton, constructors⟩
  · exact .inl positive
  · refine .inr ⟨singleton, ?_⟩
    rcases constructors with empty | ⟨ctor, view, oneCtor, oneView, fixed⟩
    · exact .inl empty
    · exact .inr ⟨ctor, view.rename rename, oneCtor, by simp only [oneView, List.map_singleton],
        fixed.rename transport fixedParams⟩

end Kernel.Proof.Inductive
