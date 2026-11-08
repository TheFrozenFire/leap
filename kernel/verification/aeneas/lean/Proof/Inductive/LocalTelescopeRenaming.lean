import Proof.Inductive.LocalAllocationRenaming
import Proof.Inductive.LocalRenamingSupport
import Proof.Inductive.TelescopeRefinement

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Complete syntactic telescope opening by typed locals. Each annotation is the current domain after simultaneous substitution of all preceding values. -/
inductive LocalTelescope : List Expr → Expr → List Local → Expr → Prop
  | exhausted {accumulated source} : (∀ a b, source ≠ .forallE a b) →
      LocalTelescope accumulated source [] (Terms.instantiateMany accumulated 0 source)
  | step {accumulated a b index fields rest} :
      LocalTelescope (accumulated ++ [.fvar index (Terms.instantiateMany accumulated 0 a)]) b fields rest →
      LocalTelescope accumulated (.forallE a b)
        (⟨index, Terms.instantiateMany accumulated 0 a⟩ :: fields) rest

/-- A callback accepting only freshly typed local expressions cannot stop at a Π. -/
def LocalTelescopeAccept (_ : List Expr) (domain : Expr) (value : Option Expr) : Prop :=
  ∃ index, value = some (.fvar index domain)

/-- The exact callback traversal of a local-allocating telescope supplies an ordered typed telescope and its complete residual. -/
theorem TelescopeOpened.local_telescope {accumulated source values result}
    (opened : TelescopeOpened LocalTelescopeAccept accumulated source values result) :
    ∃ fields, values = arguments fields ∧ LocalTelescope accumulated source fields result := by
  induction opened with
  | exhausted terminal => exact ⟨[], rfl, .exhausted terminal⟩
  | stopped rejected => obtain ⟨index, impossible⟩ := rejected; cases impossible
  | step accepted tail ih =>
    obtain ⟨index, equal⟩ := accepted
    cases Option.some.inj equal
    obtain ⟨fields, rfl, traversal⟩ := ih
    exact ⟨⟨index, _⟩ :: fields, rfl, .step traversal⟩

/-- Syntactic local opening commutes with renaming of allocation levels and all dependent annotations. -/
theorem LocalTelescope.rename {accumulated source fields result}
    (opened : LocalTelescope accumulated source fields result) (rename : Nat → Nat) :
    LocalTelescope (accumulated.map (renameLocals rename)) (renameLocals rename source)
      (fields.map (Local.rename rename)) (renameLocals rename result) := by
  induction opened with
  | @exhausted accumulated source terminal =>
    rw [rename_instantiateMany]
    refine .exhausted ?_
    cases source <;> try (intro a b impossible; cases impossible)
    exact (terminal _ _ rfl).elim
  | @step accumulated a b index fields rest tail ih =>
    simp only [List.map_append, List.map_singleton, renameLocals, rename_instantiateMany] at ih
    simpa only [renameLocals, rename_instantiateMany, List.map_cons, Local.rename] using LocalTelescope.step ih

/-- For fixed allocation levels, complete syntactic opening uniquely determines dependent field annotations and the residual. -/
theorem LocalTelescope.unique {accumulated source left right leftResult rightResult}
    (opened : LocalTelescope accumulated source left leftResult)
    (other : LocalTelescope accumulated source right rightResult)
    (identities : left.map Local.id = right.map Local.id) :
    left = right ∧ leftResult = rightResult := by
  induction opened generalizing right rightResult with
  | @exhausted accumulated source terminal =>
    cases other with
    | exhausted _ => exact ⟨rfl, rfl⟩
    | step _ => exact (terminal _ _ rfl).elim
  | @step accumulated a b index fields rest tail ih =>
    cases other with
    | exhausted terminal => exact (terminal _ _ rfl).elim
    | @step _ _ _ otherIndex otherFields otherRest otherTail =>
      have same := List.cons.inj identities
      have equalIndex : index = otherIndex := same.1
      subst otherIndex
      obtain ⟨rfl, rfl⟩ := ih otherTail same.2
      exact ⟨rfl, rfl⟩

/-- Complete local opening consumes exactly the source's syntactic Π prefix. -/
theorem LocalTelescope.count {accumulated source fields result}
    (opened : LocalTelescope accumulated source fields result) : fields.length = piArity source := by
  induction opened with
  | @exhausted accumulated source terminal =>
    cases source <;> try rfl
    exact (terminal _ _ rfl).elim
  | step tail ih => simpa only [List.length_cons, piArity] using congrArg (· + 1) ih

/-- An allocation permutation transports not just field identities but their complete dependent types and final constructor result. -/
theorem LocalTelescope.transport {accumulated source left right leftResult rightResult}
    (opened : LocalTelescope accumulated source left leftResult)
    (other : LocalTelescope accumulated source right rightResult)
    (rename : Nat ≃ Nat)
    (fixedAccumulated : accumulated.map (renameLocals rename) = accumulated)
    (fixedSource : renameLocals rename source = source)
    (identities : (left.map Local.id).map rename = right.map Local.id) :
    left.map (Local.rename rename) = right ∧ renameLocals rename leftResult = rightResult := by
  have renamed := opened.rename rename
  rw [fixedAccumulated, fixedSource] at renamed
  apply renamed.unique other
  simpa only [List.map_map, Function.comp_def, Local.rename] using identities

/-- Two fresh constructor-field openings under a fixed shared parameter prefix admit exact α-transport of all annotations and the residual. No declarative record refers to the allocated levels. -/
theorem LocalTelescope.exists_transport {shared : List Local} {accumulated source left right leftResult rightResult}
    (opened : LocalTelescope accumulated source left leftResult)
    (other : LocalTelescope accumulated source right rightResult)
    (sourceFresh : (shared.map Local.id ++ left.map Local.id).Nodup)
    (targetFresh : (shared.map Local.id ++ right.map Local.id).Nodup)
    (sourceSupported : LocalSupport (shared.map Local.id) source)
    (accumulatedSupported : ∀ value ∈ accumulated, LocalSupport (shared.map Local.id) value)
    (sharedSupported : ∀ binder ∈ shared, LocalSupport (shared.map Local.id) binder.type) :
    ∃ rename : Nat ≃ Nat, shared.map (Local.rename rename) = shared ∧
      left.map (Local.rename rename) = right ∧ renameLocals rename leftResult = rightResult := by
  obtain ⟨rename, fixed, identities⟩ := local_allocation_renaming_fixing_prefix sourceFresh targetFresh
    (by simpa only [List.length_map] using opened.count.trans other.count.symm)
  have fixedShared := rename_supported_context sharedSupported fixed
  obtain ⟨fields, residual⟩ := opened.transport other rename
    (by
      apply List.ext_getElem
      · simp
      · intro i leftBound rightBound
        rw [List.getElem_map]
        exact rename_supported (accumulatedSupported _ (List.getElem_mem rightBound)) fixed)
    (rename_supported sourceSupported fixed) identities
  exact ⟨rename, fixedShared, fields, residual⟩

end Kernel.Proof.Inductive
