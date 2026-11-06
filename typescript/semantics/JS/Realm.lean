import JS.Interp

/-!
# The realm

The initial state: the intrinsic objects (§6.1.7.4), the global environment with the value
properties of the global object (§19.1), and the built-ins.
-/

namespace JS

open JSString (ofString)

/-- Creates the intrinsics and the global environment (InitializeHostDefinedRealm, §9.6). The
global environment is declarative: global bindings are not properties of a global object. -/
def setupRealm : M Unit := do
  let objectPrototype ← allocObj { kind := .ordinary, proto := none }
  let functionPrototype ← allocObj { kind := .builtin "Function.prototype", proto := some objectPrototype }
  let arrayPrototype ← allocObj { kind := .array #[], proto := some objectPrototype }
  let stringPrototype ← allocObj { kind := .stringWrapper ⟨[]⟩, proto := some objectPrototype }
  let numberPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let booleanPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let errorPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let nativeError : M Loc := allocObj { kind := .ordinary, proto := some errorPrototype }
  let typeErrorPrototype ← nativeError
  let rangeErrorPrototype ← nativeError
  let referenceErrorPrototype ← nativeError
  let syntaxErrorPrototype ← nativeError
  let intrinsics : Intrinsics := ⟨objectPrototype, functionPrototype, arrayPrototype,
    stringPrototype, numberPrototype, booleanPrototype, errorPrototype, typeErrorPrototype,
    rangeErrorPrototype, referenceErrorPrototype, syntaxErrorPrototype⟩
  modify fun s => { s with intrinsics }
  for (l, name) in [(errorPrototype, "Error"), (typeErrorPrototype, "TypeError"),
      (rangeErrorPrototype, "RangeError"), (referenceErrorPrototype, "ReferenceError"),
      (syntaxErrorPrototype, "SyntaxError")] do
    defineBuiltinProperty l "name" (.string (ofString name))
    defineBuiltinProperty l "message" (.string (ofString ""))
  let global ← allocEnv { outer := none }
  modify fun s => { s with globalEnv := global }
  -- The value properties of the global object (§19.1).
  declare global "undefined" false (some .undefined)
  declare global "NaN" false (some (.number .nan))
  declare global "Infinity" false (some (.number .posInf))
  installBuiltins global

/-- The state in which modules are evaluated. -/
def initialState : State :=
  match (setupRealm.run default).run with
  | (.ok (), s) => s
  | (.error _, s) => s

end JS
