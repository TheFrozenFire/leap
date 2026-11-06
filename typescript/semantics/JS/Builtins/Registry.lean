import JS.Operations

/-!
# Built-in functions

A built-in function object (§10.3) is an object of kind `builtin name`; its behavior is the
`Builtin` of that name in `builtins`. A built-in receives the call operation, for callbacks and
conversions, the `this` value and the arguments.
-/

namespace JS

structure Builtin where
  name : String
  /-- [[Call]] -/
  call : CallFn → Value → List Value → M Value
  /-- [[Construct]], for built-in constructors: the call operation, the arguments and the
  new.target (§10.3.2), which is the constructor itself for `new C(…)` and the derived class for
  `super(…)`. -/
  construct : Option (CallFn → List Value → Loc → M Value) := none

/-- The argument at an index, `undefined` when absent. -/
def arg (args : List Value) (i : Nat) : Value := args.getD i .undefined

end JS

namespace JS

open JSString (ofString)

/-- CreateBuiltinFunction (§10.3.4): a function object for the built-in of the given name, with
`length` and `name` properties. -/
def makeBuiltinFunction (builtin : String) (name : String) (length : Nat) : M Loc := do
  let lengthProp : Property := .data (.number (.ofNat length)) (writable := false) (enumerable := false)
  let nameProp : Property := .data (.string (ofString name)) (writable := false) (enumerable := false)
  let props := [(lengthKey, lengthProp), (ofString "name", nameProp)]
  allocObj { kind := .builtin builtin, proto := some (← intrinsics).functionPrototype, props }

/-- Defines a non-enumerable, writable, configurable property, as the properties of the
standard built-in objects are (§18). -/
def defineBuiltinProperty (target : Loc) (key : String) (v : Value) : M Unit := do
  let p : Property := .data v (enumerable := false)
  modifyObj target fun o => { o with props := o.props ++ [(ofString key, p)] }

/-- Defines a method on a built-in object: `target[key]` is the built-in of the given name. -/
def defineMethod (target : Loc) (key : String) (builtin : String) (length : Nat) : M Unit := do
  defineBuiltinProperty target key (.object (← makeBuiltinFunction builtin key length))

/-- Defines a constant property: not writable, enumerable or configurable (like `Math.PI`). -/
def defineConstant (target : Loc) (key : String) (v : Value) : M Unit := do
  let p : Property := .data v false false false
  modifyObj target fun o => { o with props := o.props ++ [(ofString key, p)] }

end JS

namespace JS

open JSString (ofString)

/-- A built-in constructor: a built-in function object with a `prototype` property that is not
writable, enumerable or configurable, and the prototype's `constructor` property pointing back
(§10.3.4, §20, §23). -/
def makeConstructor (builtin : String) (name : String) (length : Nat) (prototype : Loc) : M Loc := do
  let f ← makeBuiltinFunction builtin name length
  defineConstant f "prototype" (.object prototype)
  defineBuiltinProperty prototype "constructor" (.object f)
  pure f

end JS
