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

/-- The identity of a Symbol value (§6.1.5): its index in the state's symbol table. -/
abbrev SymbolId := Nat

/-- ECMAScript language values (§6.1). BigInts are not in the subset. -/
inductive Value where
  | undefined
  | null
  | bool (b : Bool)
  | number (n : Number)
  | string (s : JSString)
  | symbol (s : SymbolId)
  | object (l : Loc)
  deriving DecidableEq, Repr, Inhabited

/-- The well-known symbols (§6.1.5.1), in the order of their identities in the symbol table. -/
inductive WellKnownSymbol where
  | asyncIterator | hasInstance | isConcatSpreadable | iterator | «match» | matchAll | replace
  | search | species | split | toPrimitive | toStringTag | unscopables
  deriving DecidableEq, Repr

namespace WellKnownSymbol

def all : List WellKnownSymbol :=
  [asyncIterator, hasInstance, isConcatSpreadable, iterator, .match, matchAll, replace, search,
   species, split, toPrimitive, toStringTag, unscopables]

/-- The symbol's identity: its position in `all`. -/
def id (s : WellKnownSymbol) : SymbolId := (all.idxOf? s).getD 0

/-- The name of the `Symbol` property holding the symbol (§20.4.2). -/
def name : WellKnownSymbol → String
  | asyncIterator => "asyncIterator" | hasInstance => "hasInstance"
  | isConcatSpreadable => "isConcatSpreadable" | iterator => "iterator" | .match => "match"
  | matchAll => "matchAll" | replace => "replace" | search => "search" | species => "species"
  | split => "split" | toPrimitive => "toPrimitive" | toStringTag => "toStringTag"
  | unscopables => "unscopables"

end WellKnownSymbol

/-- A property key (§6.1.7): a String or a Symbol. -/
inductive PropertyKey where
  | string (s : JSString)
  | symbol (s : SymbolId)
  deriving DecidableEq, Repr, Inhabited

instance : Coe JSString PropertyKey := ⟨.string⟩

namespace PropertyKey

def ofNat (n : Nat) : PropertyKey := .string (JSString.ofNat n)

def ofString (s : String) : PropertyKey := .string (JSString.ofString s)

def ofWellKnown (s : WellKnownSymbol) : PropertyKey := .symbol s.id

/-- The array index a key denotes (§6.1.7). -/
def isArrayIndex? : PropertyKey → Option Nat
  | .string s => s.isArrayIndex?
  | .symbol _ => none

/-- The key as a language value. -/
def toValue : PropertyKey → Value
  | .string s => .string s
  | .symbol s => .symbol s

/-- A description of the key for messages. -/
def describe : PropertyKey → String
  | .string s => s.toString
  | .symbol _ => "a symbol"

end PropertyKey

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
  name : PropertyKey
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
  | fieldInitializer (init : Expr) (name : PropertyKey)
  | defaultConstructor

/-- An ECMAScript function object's code, [[Environment]], kind and [[HomeObject]] (§10.2). -/
structure Closure where
  code : Code
  env : EnvLoc
  kind : ClosureKind
  homeObject : Option Loc

/-- The kind of a built-in collection iterator: what each step yields (the spec's key, value
and key+value). -/
inductive IterationKind where
  | key | value | keyValue
  deriving DecidableEq

/-- The [[GeneratorBrand]] of the built-in iterators (§23.1.5, §22.1.5, §24.1.5, §24.2.6). -/
inductive GeneratorBrand where
  | arrayIterator | stringIterator | mapIterator | setIterator
  deriving DecidableEq

/-- The variables the abstract closure of a built-in iterator captures, at the point where it is
suspended: CreateArrayIterator (§23.1.5.1), String.prototype[@@iterator] (§22.1.3.36),
CreateMapIterator (§24.1.5.1) and CreateSetIterator (§24.2.6.1), with the index of the next
element to visit. -/
inductive IteratorClosure where
  | array (array : Loc) (kind : IterationKind) (index : Nat)
  | string (s : JSString) (position : Nat)
  | map (map : Loc) (kind : IterationKind) (index : Nat)
  | set (set : Loc) (kind : IterationKind) (index : Nat)

/-- [[GeneratorState]] (§27.5.2) of a built-in iterator, with its suspended closure; the
suspended-start and suspended-yield states are not distinguished, as no operation on built-in
iterators observes the difference. -/
inductive GeneratorState where
  | suspended (closure : IteratorClosure)
  | executing
  | completed

/-- What kind of object an object is: its internal slots and which internal methods it has.

- `ordinary`: an ordinary object (§10.1).
- `array length writable`: an Array exotic object (§10.4.2) with its length and length
  writability; indexed properties and their attributes are in `props`.
- `arguments`: an unmapped arguments object (§10.4.4.6) with [[ParameterMap]] undefined.
- `closure c`: an ECMAScript function object (§10.2).
- `builtin name`: a built-in function object (§10.3), implemented by the built-in of that name.
- `error`: an object with an [[ErrorData]] slot (§20.5).
- `stringWrapper s`: a String exotic object (§10.4.3) wrapping `s`.
- `symbolWrapper s`: a Symbol object (§20.4.4) with [[SymbolData]] `s`.
- `map data`: a Map (§24.1.4) with [[MapData]]: its entries in insertion order, deleted ones
  `none` (the spec's empty key and value).
- `set data`: a Set (§24.2.5) with [[SetData]], deleted elements `none`.
- `generator brand state`: an iterator created by CreateIteratorFromClosure (§27.5.3.8) with
  [[GeneratorBrand]] and [[GeneratorState]].
-/
inductive ObjKind where
  | ordinary
  | array (length : Nat) (writable : Bool)
  | arguments
  | closure (c : Closure)
  | builtin (name : String)
  | error
  | stringWrapper (s : JSString)
  | symbolWrapper (s : SymbolId)
  | map (data : Array (Option (Value × Value)))
  | set (data : Array (Option Value))
  | generator (brand : GeneratorBrand) (state : GeneratorState)

/-- An object: its kind, its own properties in creation order, [[Prototype]] and
[[Extensible]]. `unmodelled` lists the keys of properties the specification (or the host)
gives the object that the semantics does not model; they are non-enumerable, and looking one
of them up aborts. -/
structure Obj where
  kind : ObjKind
  props : List (PropertyKey × Property) := []
  proto : Option Loc
  extensible : Bool := true
  unmodelled : List PropertyKey := []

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
  symbolPrototype : Loc
  iteratorPrototype : Loc
  arrayIteratorPrototype : Loc
  stringIteratorPrototype : Loc
  mapPrototype : Loc
  setPrototype : Loc
  mapIteratorPrototype : Loc
  setIteratorPrototype : Loc
  arrayValues : Loc
  deriving Inhabited

/-- The machine state: the object store, the environment store, the symbol table, and the
intrinsics. -/
structure State where
  objs : Array Obj
  envs : Array EnvRec
  /-- The [[Description]] of each Symbol value (§6.1.5), indexed by its identity. -/
  symbols : Array (Option JSString)
  /-- The GlobalSymbolRegistry List (§20.4.2.2): keys and the symbols registered for them. -/
  symbolRegistry : List (JSString × SymbolId)
  intrinsics : Intrinsics
  /-- The global environment: the outermost environment record. -/
  globalEnv : EnvLoc
  /-- The fuel of the innermost call of a built-in function, which bounds its loops that call
  ECMAScript code an unbounded number of times, such as the steps of an iterator. -/
  builtinFuel : Nat := 0

instance : Inhabited Obj := ⟨{ kind := .ordinary, proto := none }⟩
instance : Inhabited State :=
  ⟨{ objs := #[], envs := #[], symbols := #[], symbolRegistry := [], intrinsics := default,
     globalEnv := 0 }⟩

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

/-- The fuel of the running built-in function (`State.builtinFuel`). -/
def builtinFuel : M Nat := do pure (← get).builtinFuel

/-- A new Symbol value with the given [[Description]]. -/
def allocSymbol (description : Option JSString) : M SymbolId := do
  let s ← get
  set { s with symbols := s.symbols.push description }
  pure s.symbols.size

/-- The [[Description]] of a Symbol value. -/
def symbolDescription (sym : SymbolId) : M (Option JSString) := do
  match (← get).symbols[sym]? with
  | some d => pure d
  | none => unsupported s!"dangling symbol {sym}"

end JS
