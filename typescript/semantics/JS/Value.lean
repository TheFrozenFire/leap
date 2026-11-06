import JS.Syntax

/-!
# Values and the machine state

ECMAScript language values (§6.1), objects with their properties (§6.1.7, §10), environment
records (§9.1) and the state an evaluation runs in.

Objects and environment records live in two stores indexed by natural numbers, so that object
identity, aliasing and closures over mutable variables are faithful.
-/

namespace JS

/-- The address of an object in the object store. -/
abbrev Loc := Nat

/-- The address of an environment record. -/
abbrev EnvLoc := Nat

/-- ECMAScript language values (§6.1). Symbols and BigInts are not in the subset. -/
inductive Value where
  | undefined
  | null
  | bool (b : Bool)
  | number (n : Number)
  | string (s : JSString)
  | object (l : Loc)
  deriving DecidableEq, Repr, Inhabited

/-- A property (§6.1.7.1): a data property with its value and [[Writable]], or an accessor
property with its [[Get]] and [[Set]], each a function object or `undefined`; both with
[[Enumerable]] and [[Configurable]]. -/
inductive Property where
  | data (value : Value) (writable : Bool := true) (enumerable : Bool := true)
      (configurable : Bool := true)
  | accessor (get set : Value) (enumerable : Bool) (configurable : Bool)
  deriving DecidableEq, Repr, Inhabited

def Property.enumerable : Property → Bool
  | .data _ _ e _ | .accessor _ _ e _ => e

def Property.configurable : Property → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

/-- [[ConstructorKind]] of a constructor (§10.2): whether it creates its `this` value (`base`)
or receives it from `super(…)` (`derived`). -/
inductive ConstructorKind where
  | base | derived
  deriving DecidableEq, Repr, Inhabited

/-- A ClassFieldDefinition Record (§6.2.11): a field's name and its initializer, a function
object (§15.7.10). -/
structure ClassField where
  name : JSString
  initializer : Option Loc

/-- What kind of ECMAScript function object (§10.2) a closure is, with the internal slots that
depend on it:

- `arrow`: an arrow function: [[ThisMode]] lexical, no [[Construct]].
- `normal`: a function declaration or expression: [[Construct]] with [[ConstructorKind]] base.
- `method`: a method, getter, setter or class field initializer: no [[Construct]].
- `classConstructor kind fields`: a class constructor ([[IsClassConstructor]] true) with its
  [[ConstructorKind]] and [[Fields]]. -/
inductive ClosureKind where
  | arrow
  | normal
  | method
  | classConstructor (kind : ConstructorKind) (fields : List ClassField)

/-- [[ECMAScriptCode]] and [[FormalParameters]] of a function object: a function, the
initializer of a class field with its [[ClassFieldInitializerName]] (§15.7.10), or the default
constructor of a class (the abstract closure of §15.7.14, step 14.a). -/
inductive Code where
  | function (f : Function)
  | fieldInitializer (init : Expr) (name : JSString)
  | defaultConstructor

/-- An ECMAScript function object's code, [[Environment]], kind and [[HomeObject]] (§10.2). -/
structure Closure where
  code : Code
  env : EnvLoc
  kind : ClosureKind
  homeObject : Option Loc

/-- What kind of object an object is: its internal slots and which internal methods it has.

- `ordinary`: an ordinary object (§10.1).
- `array length writable`: an Array exotic object (§10.4.2) with its length and length
  writability; indexed properties and their attributes are in `props`.
- `arguments`: an unmapped arguments object (§10.4.4.6) with [[ParameterMap]] undefined.
- `closure c`: an ECMAScript function object (§10.2).
- `builtin name`: a built-in function object (§10.3), implemented by the built-in of that name.
- `error`: an object with an [[ErrorData]] slot (§20.5).
- `stringWrapper s`: a String exotic object (§10.4.3) wrapping `s`.
-/
inductive ObjKind where
  | ordinary
  | array (length : Nat) (writable : Bool)
  | arguments
  | closure (c : Closure)
  | builtin (name : String)
  | error
  | stringWrapper (s : JSString)

/-- An object: its kind, its own properties in creation order, [[Prototype]] and
[[Extensible]]. `unmodelled` lists the keys of properties the specification (or the host)
gives the object that the semantics does not model; they are non-enumerable, and looking one
of them up aborts.
`toStringTag` is the value of an own @@toStringTag property, which intrinsics such as `Math`
and `JSON` have (§21.3.1.1, §25.5.3); symbols are otherwise not in the subset. -/
structure Obj where
  kind : ObjKind
  props : List (JSString × Property) := []
  proto : Option Loc
  extensible : Bool := true
  unmodelled : List JSString := []
  toStringTag : Option JSString := none
  /-- The own @@iterator property; symbol values and explicit symbol keys are outside the subset. -/
  iteratorProperty : Option Property := none

/-- A binding of a declarative environment record (§9.1.1.1): uninitialized (`value = none`) in
the temporal dead zone, and immutable for `const`. -/
structure Binding where
  value : Option Value
  mutable : Bool
  deriving Inhabited

/-- The `this` binding of a function environment record (§9.1.1.3) or of the module environment
record (§9.1.1.5): [[ThisValue]], `none` while [[ThisBindingStatus]] is uninitialized (in a
derived constructor before `super(…)` returns), [[FunctionObject]] (`none` for the module) and
[[NewTarget]]. -/
structure ThisBinding where
  value : Option Value
  functionObject : Option Loc
  newTarget : Value
  deriving Inhabited

/-- A declarative environment record with its outer environment (§9.1). The environment records
with a `this` binding (HasThisBinding) are those of functions other than arrow functions and the
module's. `unmodelled` lists names the record binds in the specification that the semantics
does not model, resolving one of them aborts. -/
structure EnvRec where
  vars : List (String × Binding) := []
  outer : Option EnvLoc
  thisBinding : Option ThisBinding := none
  unmodelled : List String := []
  deriving Inhabited

/-- The intrinsic objects (§6.1.7.4) the semantics refers to directly. -/
structure Intrinsics where
  objectPrototype : Loc
  functionPrototype : Loc
  arrayPrototype : Loc
  stringPrototype : Loc
  numberPrototype : Loc
  booleanPrototype : Loc
  errorPrototype : Loc
  typeErrorPrototype : Loc
  rangeErrorPrototype : Loc
  referenceErrorPrototype : Loc
  syntaxErrorPrototype : Loc
  throwTypeError : Loc
  arrayValues : Loc
  stringIterator : Loc
  deriving Inhabited

/-- The machine state: the object store, the environment store, and the intrinsics. -/
structure State where
  objs : Array Obj
  envs : Array EnvRec
  intrinsics : Intrinsics
  /-- The global environment: the outermost environment record. -/
  globalEnv : EnvLoc

instance : Inhabited Obj := ⟨{ kind := .ordinary, proto := none }⟩
instance : Inhabited State := ⟨{ objs := #[], envs := #[], intrinsics := default, globalEnv := 0 }⟩

/-- Why an evaluation stopped without a normal result: a JavaScript exception, running out of
fuel, or reaching a construct the semantics does not model. `unsupported` never stands for
JavaScript behavior; a result that depends on it is no result. -/
inductive Abort where
  | throw (v : Value)
  | outOfFuel
  | unsupported (what : String)
  deriving Inhabited

/-- Evaluation: a computation on the state that can abort. The state is kept when it aborts,
so that the effects before a `throw` persist when the exception is caught. -/
abbrev M := ExceptT Abort (StateM State)

/-- The native errors the semantics throws (§20.5.5). -/
inductive ErrorKind where
  | type | range | reference | syntax
  deriving DecidableEq, Repr

/-- How a function call is made: callee, `this` value, arguments. Operations that may call
JavaScript code take it as a parameter. -/
abbrev CallFn := Value → Value → List Value → M Value

namespace State

def obj? (s : State) (l : Loc) : Option Obj := s.objs[l]?

def env? (s : State) (l : EnvLoc) : Option EnvRec := s.envs[l]?

end State

/-- Fails with `unsupported`: the result depends on something the semantics does not model. -/
def unsupported (what : String) : M α := throw (.unsupported what)

def getObj (l : Loc) : M Obj := do
  match (← get).obj? l with
  | some o => pure o
  | none => unsupported s!"dangling object reference {l}"

def setObj (l : Loc) (o : Obj) : M Unit :=
  modify fun s => { s with objs := s.objs.set! l o }

def modifyObj (l : Loc) (f : Obj → Obj) : M Unit := do
  setObj l (f (← getObj l))

def allocObj (o : Obj) : M Loc := do
  let s ← get
  set { s with objs := s.objs.push o }
  pure s.objs.size

def getEnv (l : EnvLoc) : M EnvRec := do
  match (← get).env? l with
  | some e => pure e
  | none => unsupported s!"dangling environment reference {l}"

def setEnv (l : EnvLoc) (e : EnvRec) : M Unit :=
  modify fun s => { s with envs := s.envs.set! l e }

def allocEnv (e : EnvRec) : M EnvLoc := do
  let s ← get
  set { s with envs := s.envs.push e }
  pure s.envs.size

def intrinsics : M Intrinsics := do pure (← get).intrinsics

end JS
