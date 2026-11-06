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
  (fragment_moduleSafety sort_hasModule sort_fragment k).1

/-- Evaluating `mergeSort.ts` from the initial realm binds `mergeSort` to a function of its
declared type, unless it throws or runs out of fuel or a resource limit. -/
theorem mergeSort_moduleSafety (k : Nat) :
    ModuleOutcome mergeSortModule mergeSortSig ((evalModule k mergeSortModule).run initialState) :=
  (fragment_moduleSafety mergeSort_hasModule mergeSort_fragment k).1

/-- Calling an export of a sort type, in the state a module of the fragment leaves, on arguments
of the parameter types completes as the type says. -/
theorem export_callSafety {m : Module} {sig : List (String × Ty)} {e : String} {k : Nat} {menv : EnvLoc}
    {s : State} (hm : HasModule m sig) (hfo : Stmt.listInFragment m.body = true)
    (he : (e, e) ∈ m.exports) (hsig : (e, sortTy) ∈ sig)
    (hk : (evalModule k m).run initialState = (.ok menv, s)) :
    ∃ W b f, StoreOK W s ∧ LibraryOK W s ∧ BindingAt s menv e menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) := by
  have h := fragment_moduleSafety hm hfo k
  rw [hk] at h
  obtain ⟨⟨W, hs, hl, hex⟩, hfc⟩ := h
  obtain ⟨b, f, hb, hv, hft⟩ := hex e e sortTy he hsig
  refine ⟨W, b, f, hs, hl, hb, hv, fun k' args ha hav => ?_⟩
  have := fragment_callSafety W f sortTy hft [] .unknown [.array .number false] none (.array .number false) []
    rfl rfl (fun _ h => by cases h) W s k' .undefined args (WorldExtends.refl W) hs hl (hfc _ _ rfl)
    (by simp [ValueHasType]) trivial (by simpa using ha) hav
  simpa using this

/-- Calling `sort`, once `sort.ts` has evaluated, on a number array completes as its type says:
with a number array, a throw, or running out of fuel or a resource limit. -/
theorem sort_callSafety {k : Nat} {menv : EnvLoc} {s : State}
    (hk : (evalModule k sortModule).run initialState = (.ok menv, s)) :
    ∃ W b f, StoreOK W s ∧ LibraryOK W s ∧ BindingAt s menv "sort" menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) :=
  export_callSafety sort_hasModule sort_fragment (by unfold sortModule; decide +kernel) (by simp [sortSig]) hk

/-- Calling `mergeSort`, once `mergeSort.ts` has evaluated, on a number array completes as its
type says. -/
theorem mergeSort_callSafety {k : Nat} {menv : EnvLoc} {s : State}
    (hk : (evalModule k mergeSortModule).run initialState = (.ok menv, s)) :
    ∃ W b f, StoreOK W s ∧ LibraryOK W s ∧ BindingAt s menv "mergeSort" menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) :=
  export_callSafety mergeSort_hasModule mergeSort_fragment (by unfold mergeSortModule; decide +kernel)
    (by simp [mergeSortSig]) hk

end Sorting
