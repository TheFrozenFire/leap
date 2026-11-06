import JS.Logic.Fuel
import JS.Logic.Methods

/-!
# Admissible built-ins

The built-ins the sorting examples call are admissible (`AdmissibleBuiltin`): `Array.prototype.push`,
`Array.prototype.slice`, `Math.floor`, `Array.prototype.values` (the realm's
`Array.prototype[@@iterator]`) and `%ArrayIteratorPrototype%.next`; and the promise, generator and
host built-ins whose loops do not depend on fuel.
-/

namespace JS.Logic

section certified

open Builtins.Array Builtins.Iterator

theorem push_admissible : AdmissibleBuiltin { name := "Array.prototype.push", call := fun _ => push } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only
  unfold push; mono

theorem slice_admissible : AdmissibleBuiltin { name := "Array.prototype.slice", call := fun _ => slice } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only
  unfold slice; mono

theorem floor_admissible :
    AdmissibleBuiltin { name := "Math.floor", call := fun _ => Builtins.Math.exactUnary "floor" } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only
  unfold Builtins.Math.exactUnary; mono

theorem values_admissible :
    AdmissibleBuiltin { name := "Array.prototype.values", call := fun _ => iterator .value } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only
  unfold iterator; mono

theorem arrayIteratorNext_admissible :
    AdmissibleBuiltin
      { name := "%ArrayIteratorPrototype%.next", call := fun _ call this _ => Builtins.Iterator.generatorResume call this .arrayIterator } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only
  have : ∀ c, resumeClosure call c ⊑ resumeClosure call' c := by
    intro c; cases c <;> (unfold resumeClosure; mono)
  unfold Builtins.Iterator.generatorResume; mono

/-- The built-ins the sorts call are the admissible ones above. -/
theorem certified_builtins :
    findBuiltin "Array.prototype.push" = some { name := "Array.prototype.push", call := fun _ => push } ∧
    findBuiltin "Array.prototype.slice" = some { name := "Array.prototype.slice", call := fun _ => slice } ∧
    findBuiltin "Math.floor" = some { name := "Math.floor", call := fun _ => Builtins.Math.exactUnary "floor" } ∧
    findBuiltin "Array.prototype.values" = some { name := "Array.prototype.values", call := fun _ => iterator .value } ∧
    findBuiltin "%ArrayIteratorPrototype%.next" =
      some { name := "%ArrayIteratorPrototype%.next", call := fun _ call this _ => Builtins.Iterator.generatorResume call this .arrayIterator } :=
  ⟨findBuiltin_push, findBuiltin_slice, findBuiltin_floor, findBuiltin_values, findBuiltin_next⟩

end certified

section promises

/-! The promise, generator-intrinsic and host built-ins other than the Promise combinators
(`Promise.all`, `allSettled`, `any`, `race`), whose loops are bounded by their fuel. -/

set_option maxHeartbeats 4000000 in
theorem Promise_prototype_then_admissible :
    AdmissibleBuiltin { name := "Promise.prototype.then", call := fun _ => Builtins.Promise.«then» } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.«then»; mono

set_option maxHeartbeats 4000000 in
theorem Promise_prototype_catch_admissible :
    AdmissibleBuiltin { name := "Promise.prototype.catch", call := fun _ => Builtins.Promise.«catch» } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.«catch»; mono

set_option maxHeartbeats 4000000 in
theorem Promise_prototype_finally_admissible :
    AdmissibleBuiltin { name := "Promise.prototype.finally", call := fun _ => Builtins.Promise.«finally» } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.«finally»; mono

set_option maxHeartbeats 4000000 in
theorem Promise_reject_admissible :
    AdmissibleBuiltin { name := "Promise.reject", call := fun _ => Builtins.Promise.reject } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.reject; mono

set_option maxHeartbeats 4000000 in
theorem Promise_resolve_admissible :
    AdmissibleBuiltin { name := "Promise.resolve", call := fun _ => Builtins.Promise.resolve } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.resolve; mono

set_option maxHeartbeats 4000000 in
theorem Promise_try_admissible :
    AdmissibleBuiltin { name := "Promise.try", call := fun _ => Builtins.Promise.«try» } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.«try»; mono

set_option maxHeartbeats 4000000 in
theorem Promise_withResolvers_admissible :
    AdmissibleBuiltin { name := "Promise.withResolvers", call := fun _ => Builtins.Promise.withResolvers } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Builtins.Promise.withResolvers; mono

set_option maxHeartbeats 4000000 in
theorem console_log_admissible :
    AdmissibleBuiltin { name := "console.log", call := fun _ => Host.consoleLog } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Host.consoleLog; mono

set_option maxHeartbeats 4000000 in
theorem setTimeout_admissible :
    AdmissibleBuiltin { name := "setTimeout", call := fun _ => Host.setTimeout } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Host.setTimeout; mono

set_option maxHeartbeats 4000000 in
theorem clearTimeout_admissible :
    AdmissibleBuiltin { name := "clearTimeout", call := fun _ => Host.clearTimeout } := by
  refine ⟨fun _ _ _ call call' h t args => ?_, fun c hc => by cases hc⟩
  dsimp only; unfold Host.clearTimeout; mono

theorem promise_admissible : AdmissibleBuiltin
    { name := "Promise", call := fun _ _ _ _ => JS.throwError .type "Promise constructor cannot be invoked without 'new'",
      construct := some fun _ => Builtins.Promise.constructPromise } := by
  refine ⟨fun _ _ _ _ _ _ _ _ => Approx.refl _, fun c hc => ?_⟩
  cases hc
  intro _ _ _ call call' h args l
  dsimp only; unfold Builtins.Promise.constructPromise; mono

theorem dynamicFunction_admissible (name : String) : AdmissibleBuiltin
    { name := name, call := fun _ => Builtins.Generator.dynamicFunction,
      construct := some fun _ call args _ => Builtins.Generator.dynamicFunction call .undefined args } :=
  ⟨fun _ _ _ _ _ _ _ _ => Approx.refl _, fun c hc => by cases hc; exact fun _ _ _ _ _ _ _ _ => Approx.refl _⟩

set_option maxRecDepth 100000 in
/-- The built-ins above are the realm's of their names. -/
theorem certified_promise_builtins :
    findBuiltin "Promise.prototype.then" = some { name := "Promise.prototype.then", call := fun _ => Builtins.Promise.«then» } ∧
    findBuiltin "Promise.prototype.catch" = some { name := "Promise.prototype.catch", call := fun _ => Builtins.Promise.«catch» } ∧
    findBuiltin "Promise.prototype.finally" = some { name := "Promise.prototype.finally", call := fun _ => Builtins.Promise.«finally» } ∧
    findBuiltin "Promise.reject" = some { name := "Promise.reject", call := fun _ => Builtins.Promise.reject } ∧
    findBuiltin "Promise.resolve" = some { name := "Promise.resolve", call := fun _ => Builtins.Promise.resolve } ∧
    findBuiltin "Promise.try" = some { name := "Promise.try", call := fun _ => Builtins.Promise.«try» } ∧
    findBuiltin "Promise.withResolvers" = some { name := "Promise.withResolvers", call := fun _ => Builtins.Promise.withResolvers } ∧
    findBuiltin "console.log" = some { name := "console.log", call := fun _ => Host.consoleLog } ∧
    findBuiltin "setTimeout" = some { name := "setTimeout", call := fun _ => Host.setTimeout } ∧
    findBuiltin "clearTimeout" = some { name := "clearTimeout", call := fun _ => Host.clearTimeout } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end promises

end JS.Logic
