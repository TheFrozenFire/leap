import JS.Types.Import
import JS.Types.Check
import JS.Types.Safety

/-!
# Type safety of the sorting modules

The type checker accepts both sorting modules, evaluated in the kernel, and both lie in the
fragment the safety proof covers. So evaluating either module from the initial realm reaches no
unmodelled case, and when it completes it binds its exports to functions of their declared types.
-/

namespace Sorting

open JS JS.Types

import_typed_js "../sorting/sort.ts"
import_typed_js "../sorting/mergeSort.ts"

/-- The type of a sort: a function from number arrays to number arrays. -/
abbrev sortTy : Ty := .fn [] .unknown [.array .number false] none (.array .number false)

/-- The export types of `sort.ts`. -/
abbrev sortSig : List (String × Ty) :=
  [("insert", .fn [] .unknown [.number, .array .number false] none (.array .number false)), ("sort", sortTy)]

/-- The export types of `mergeSort.ts`. -/
abbrev mergeSortSig : List (String × Ty) := [("mergeSort", sortTy)]

private theorem typecheck_eq {tm : TypedModule} {sig : List (String × Ty)} (h : (typecheck tm).toOption = some sig) :
    typecheck tm = .ok sig := by
  cases hc : typecheck tm <;> rw [hc] at h <;> cases h; rfl

/-- The module of `sort.ts`, irreducible so that elaboration does not evaluate its body. -/
@[irreducible] def sortModule : Module := sort.typedModule.module

/-- The module of `mergeSort.ts`, irreducible so that elaboration does not evaluate its body. -/
@[irreducible] def mergeSortModule : Module := mergeSort.typedModule.module

theorem sort_hasModule : HasModule sortModule sortSig := by
  unfold sortModule; exact typecheck_sound (typecheck_eq (by decide +kernel))

theorem mergeSort_hasModule : HasModule mergeSortModule mergeSortSig := by
  unfold mergeSortModule; exact typecheck_sound (typecheck_eq (by decide +kernel))

theorem sort_fragment : Stmt.listInFragment sortModule.body = true := by
  unfold sortModule; decide +kernel

theorem mergeSort_fragment : Stmt.listInFragment mergeSortModule.body = true := by
  unfold mergeSortModule; decide +kernel

/-- Evaluating `sort.ts` from the initial realm binds `insert` and `sort` to functions of their
declared types, unless it throws or runs out of fuel or a resource limit. -/
theorem sort_moduleSafety (k : Nat) :
    ModuleOutcome sortModule sortSig ((evalModule k sortModule).run initialState) :=
  fragment_moduleSafety sort_hasModule sort_fragment k

/-- Evaluating `mergeSort.ts` from the initial realm binds `mergeSort` to a function of its
declared type, unless it throws or runs out of fuel or a resource limit. -/
theorem mergeSort_moduleSafety (k : Nat) :
    ModuleOutcome mergeSortModule mergeSortSig ((evalModule k mergeSortModule).run initialState) :=
  fragment_moduleSafety mergeSort_hasModule mergeSort_fragment k

end Sorting
