import JS.Types.Import
import JS.Types.Check
import JS.Types.Safety

/-!
# Type safety of the sorting modules

The type checker accepts both sorting modules, evaluated in the kernel. So evaluating the program
of either module from the initial realm reaches no unmodelled case, and when the module's
evaluation does not throw it binds its exports to functions of their declared types.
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

/-- Evaluating the program of `sort.ts` from the initial realm binds `insert` and `sort` to
functions of their declared types, unless it throws or runs out of fuel or a resource limit. -/
theorem sort_moduleSafety (file : String) (k : Nat) :
    ModuleOutcome sortModule sortSig ((evalProgram k ⟨[⟨file, sortModule, []⟩]⟩).run initialState) :=
  moduleSafety _ _ sort_hasModule file k

/-- Evaluating the program of `mergeSort.ts` from the initial realm binds `mergeSort` to a
function of its declared type, unless it throws or runs out of fuel or a resource limit. -/
theorem mergeSort_moduleSafety (file : String) (k : Nat) :
    ModuleOutcome mergeSortModule mergeSortSig ((evalProgram k ⟨[⟨file, mergeSortModule, []⟩]⟩).run initialState) :=
  moduleSafety _ _ mergeSort_hasModule file k

/-- Calling an export of a sort type, in the state the program of a typed module leaves when its
evaluation does not throw, on arguments of the parameter types completes as the type says. -/
theorem export_callSafety {m : Module} {sig : List (String × Ty)} {e file : String} {k : Nat} {v : Value}
    {s : State} (hm : HasModule m sig)
    (he : (e, e) ∈ m.exports) (hsig : (e, sortTy) ∈ sig)
    (hk : (evalProgram k ⟨[⟨file, m, []⟩]⟩).run initialState = (.ok v, s))
    (hev : (s.modules[0]?).bind (·.evaluationError) = none) :
    ∃ W menv b f, StoreOK W s ∧ LibraryOK W s ∧ (s.modules[0]?).bind (·.environment) = some menv ∧
      BindingAt s menv e menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) := by
  have h := typed_moduleSafety hm file k
  rw [hk] at h
  obtain ⟨⟨W, hs, hl, hex⟩, hfc⟩ := h
  obtain ⟨menv, hmenv, hex⟩ := hex hev
  obtain ⟨b, f, hb, hv, hft⟩ := hex e e sortTy he hsig
  refine ⟨W, menv, b, f, hs, hl, hmenv, hb, hv, fun k' args ha hav => ?_⟩
  have := fragment_callSafety W f sortTy hft [] .unknown [.array .number false] none (.array .number false) []
    rfl rfl (fun _ h => by cases h) W s k' .undefined args (WorldExtends.refl W) hs hl (hfc _ _ rfl)
    (by simp [ValueHasType]) trivial (by simpa using ha) hav
  simpa using this

/-- Calling `sort`, once the program of `sort.ts` has evaluated without throwing, on a number
array completes as its type says: with a number array, a throw, or running out of fuel or a
resource limit. -/
theorem sort_callSafety {file : String} {k : Nat} {v : Value} {s : State}
    (hk : (evalProgram k ⟨[⟨file, sortModule, []⟩]⟩).run initialState = (.ok v, s))
    (hev : (s.modules[0]?).bind (·.evaluationError) = none) :
    ∃ W menv b f, StoreOK W s ∧ LibraryOK W s ∧ (s.modules[0]?).bind (·.environment) = some menv ∧
      BindingAt s menv "sort" menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) :=
  export_callSafety sort_hasModule (by unfold sortModule; decide +kernel) (by simp [sortSig]) hk hev

/-- Calling `mergeSort`, once the program of `mergeSort.ts` has evaluated without throwing, on a
number array completes as its type says. -/
theorem mergeSort_callSafety {file : String} {k : Nat} {v : Value} {s : State}
    (hk : (evalProgram k ⟨[⟨file, mergeSortModule, []⟩]⟩).run initialState = (.ok v, s))
    (hev : (s.modules[0]?).bind (·.evaluationError) = none) :
    ∃ W menv b f, StoreOK W s ∧ LibraryOK W s ∧ (s.modules[0]?).bind (·.environment) = some menv ∧
      BindingAt s menv "mergeSort" menv b ∧ b.value = some f ∧
      ∀ k' args, ArgsHaveTypes W args [.array .number false] none → (∀ a ∈ args, a.Valid s) →
        CallOutcome W s (.array .number false) ((callFunction k' f .undefined args).run s) :=
  export_callSafety mergeSort_hasModule (by unfold mergeSortModule; decide +kernel)
    (by simp [mergeSortSig]) hk hev

end Sorting
