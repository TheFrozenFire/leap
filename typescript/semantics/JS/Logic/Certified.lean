import JS.Logic.Fuel

/-!
# Admissible built-ins

The built-ins the sorting examples call are admissible (`AdmissibleBuiltin`): `Array.prototype.push`,
`Array.prototype.slice`, `Math.floor`, `Array.prototype.values` (the realm's
`Array.prototype[@@iterator]`) and `%ArrayIteratorPrototype%.next`.
-/

namespace JS.Logic

section certified

open Builtins.Array Builtins.Iterator

theorem push_admissible : AdmissibleBuiltin { name := "Array.prototype.push", call := push } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  unfold push; mono

theorem slice_admissible : AdmissibleBuiltin { name := "Array.prototype.slice", call := slice } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  unfold slice; mono

theorem floor_admissible :
    AdmissibleBuiltin { name := "Math.floor", call := Builtins.Math.exactUnary "floor" } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  unfold Builtins.Math.exactUnary; mono

theorem values_admissible :
    AdmissibleBuiltin { name := "Array.prototype.values", call := iterator .value } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  unfold iterator; mono

theorem arrayIteratorNext_admissible :
    AdmissibleBuiltin
      { name := "%ArrayIteratorPrototype%.next", call := fun call this _ => generatorResume call this .arrayIterator } := by
  refine ⟨fun call call' h t args => ?_, fun c hc => by cases hc⟩
  have : ∀ c, resumeClosure call c ⊑ resumeClosure call' c := by
    intro c; cases c <;> (unfold resumeClosure; mono)
  simp only []; unfold generatorResume; mono

set_option maxRecDepth 100000 in
/-- The built-ins the sorts call are the admissible ones above. -/
theorem certified_builtins :
    findBuiltin "Array.prototype.push" = some { name := "Array.prototype.push", call := push } ∧
    findBuiltin "Array.prototype.slice" = some { name := "Array.prototype.slice", call := slice } ∧
    findBuiltin "Math.floor" = some { name := "Math.floor", call := Builtins.Math.exactUnary "floor" } ∧
    findBuiltin "Array.prototype.values" = some { name := "Array.prototype.values", call := iterator .value } ∧
    findBuiltin "%ArrayIteratorPrototype%.next" =
      some { name := "%ArrayIteratorPrototype%.next", call := fun call this _ => generatorResume call this .arrayIterator } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end certified

end JS.Logic
