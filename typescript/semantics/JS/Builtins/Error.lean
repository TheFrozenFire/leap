import JS.Builtins.Object

namespace JS.Builtins.Error

open JSString (ofString)

/-- Error (§20.5.1.1), NativeError (§20.5.6.1.1), and InstallErrorCause (§20.5.8.1). -/
def constructor (name : String) (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let i ← intrinsics
  let proto := match name with
    | "TypeError" => i.typeErrorPrototype
    | "RangeError" => i.rangeErrorPrototype
    | "ReferenceError" => i.referenceErrorPrototype
    | "SyntaxError" => i.syntaxErrorPrototype
    | _ => i.errorPrototype
  let o ← allocObj { kind := .error, proto := some proto, unmodelled := [ofString "stack"] }
  unless arg args 0 == .undefined do
    defineBuiltinProperty o "message" (.string (← toJSString call (arg args 0)))
  if let .object options := arg args 1 then
    if ← hasProperty options (ofString "cause") then
      defineBuiltinProperty o "cause" (← getProp options (ofString "cause"))
  pure (.object o)

/-- Error.prototype.toString (§20.5.3.4). -/
def toString (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let .object o := this | throwError .type "Error.prototype.toString requires an object"
  let name ← getProp o (ofString "name")
  let name ← if name == .undefined then pure (ofString "Error") else toJSString call name
  let message ← getProp o (ofString "message")
  let message ← if message == .undefined then pure (ofString "") else toJSString call message
  pure (.string (if name.length == 0 then message else if message.length == 0 then name
    else name ++ ofString ": " ++ message))

def names : List String := ["Error", "TypeError", "RangeError", "ReferenceError", "SyntaxError"]

def builtins : List Builtin :=
  names.map (fun name => ({ name := name, call := constructor name, construct := some (fun call args _ => constructor name call .undefined args) } : Builtin)) ++
  [{ name := "Error.prototype.toString", call := toString }]

/-- Installs Error and the NativeError constructors (§20.5). -/
def install (global : EnvLoc) : M Unit := do
  let i ← intrinsics
  let errorCtor ← makeConstructor "Error" "Error" 1 i.errorPrototype
  Object.declareGlobal global "Error" (.object errorCtor)
  for (name, proto) in [("TypeError", i.typeErrorPrototype),
      ("RangeError", i.rangeErrorPrototype), ("ReferenceError", i.referenceErrorPrototype),
      ("SyntaxError", i.syntaxErrorPrototype)] do
    let ctor ← makeConstructor name name 1 proto
    modifyObj ctor fun o => { o with proto := some errorCtor }
    Object.declareGlobal global name (.object ctor)
  defineMethod i.errorPrototype "toString" "Error.prototype.toString" 0

end JS.Builtins.Error
