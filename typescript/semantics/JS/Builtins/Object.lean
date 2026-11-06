import JS.Builtins.Registry

namespace JS.Builtins.Object

open JSString (ofString)

/-- ToObject (§7.1.18). Number and Boolean wrapper internal slots are outside the heap model. -/
def toObject (v : Value) : M Loc := do
  match v with
  | .object l => pure l
  | .undefined | .null => throwError .type "Cannot convert undefined or null to object"
  | .string s => allocObj { kind := .stringWrapper s, proto := some (← intrinsics).stringPrototype }
  | _ => unsupported "Number or Boolean wrapper internal slots"

/-- Creates a mutable declarative global binding (§9.1.1.1). -/
def declareGlobal (global : EnvLoc) (name : String) (value : Value) : M Unit := do
  let e ← getEnv global
  setEnv global { e with vars := e.vars ++ [(name, { value := some value, mutable := true })] }

/-- ToLength (§7.1.20), bounded by the largest safe integer. -/
def toLength (call : CallFn) (v : Value) : M Nat := do
  let n := (← toNumber call v).toIntegerOrInfinity
  if n.isNegative || n.isZero then return 0
  if !n.isFinite then return 9007199254740991
  match n.toRat? with
  | some r => pure (min r.floor.toNat 9007199254740991)
  | none => unsupported "a finite Number without a rational value"

/-- LengthOfArrayLike (§7.3.18). -/
def lengthOfArrayLike (call : CallFn) (o : Loc) : M Nat := do
  toLength call (← getProp call o lengthKey)

/-- [[Delete]] (§10.1.10), including Array and String exotic own properties. -/
def deleteProperty (o : Loc) (key : JSString) : M Bool := do
  let obj ← getObj o
  let some prop := obj.ownProperty? key | do
    if obj.unmodelled.contains key then unsupported "deleting an unmodelled own property"
    return true
  if !prop.configurable then return false
  setObj o { obj with props := obj.props.filter (·.1 != key) }
  pure true

/-- DeletePropertyOrThrow (§7.3.10). -/
def deletePropertyOrThrow (o : Loc) (key : JSString) : M Unit := do
  unless ← deleteProperty o key do throwError .type "Cannot delete property"

/-- Set with Throw true (§7.3.4). -/
def set (call : CallFn) (o : Loc) (key : JSString) (v : Value) : M Unit := do
  unless ← objSet call o key v (.object o) do throwError .type "Cannot assign property"

/-- Object (§20.1.1.1) when called or constructed with NewTarget Object, steps 2 and 3. -/
def constructor (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  match arg args 0 with
  | .undefined | .null => pure (.object (← allocOrdinary))
  | v => pure (.object (← toObject v))

/-- EnumerableOwnProperties (§7.3.23), used by Object.keys/values/entries (§20.1.2.19, §20.1.2.24, §20.1.2.5). -/
def enumerable (mode : String) (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let o ← toObject (arg args 0)
  let keys ← enumerationKeys o
  let mut values := []
  for k in keys do
    if let some p ← getOwnProperty? o k then
      if p.enumerable then
        let v ← if mode == "keys" then pure (.string k) else getProp call o k
        let v ← if mode == "entries" then
          pure (.object (← allocArray [.string k, v])) else pure v
        values := values ++ [v]
  pure (.object (← allocArray values))

/-- Object.assign (§20.1.2.1). -/
def assign (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let target ← toObject (arg args 0)
  for source in args.drop 1 do
    unless source == .undefined || source == .null do
      let sourceObj ← toObject source
      let hasIterator := (← getObj sourceObj).iteratorProperty.isSome
      for key in ← enumerationKeys sourceObj do
        if let some p ← getOwnProperty? sourceObj key then
          if p.enumerable then set call target key (← getProp call sourceObj key)
      if hasIterator then
        if let some p := (← getObj sourceObj).iteratorProperty then
          if p.enumerable then setIteratorProperty call target (← propertyValue call (some p) source)
  pure (.object target)

/-- Object.fromEntries (§20.1.2.7), with the intrinsic array iterator (§23.1.5.2.1). -/
partial def fromEntries (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let iterable := arg args 0
  if iterable == .undefined || iterable == .null then throwError .type "Value is not iterable"
  let result ← allocOrdinary
  let source ← match iterable with
    | .object source => pure source
    | .string _ => unsupported "fromEntries on a string iterable"
    | _ => throwError .type "Value is not iterable"
  match ← intrinsicIteratorKind call (.object source) with
  | .array => pure ()
  | .string => unsupported "fromEntries on a string iterable"
  | .absent => throwError .type "Value is not iterable"
  let mut i := 0
  repeat
    let len ← lengthOfArrayLike call source
    if i ≥ len then break
    let .object pair ← getProp call source (.ofNat i) | throwError .type "Iterator value is not an object"
    let key ← getProp call pair (.ofNat 0)
    let value ← getProp call pair (.ofNat 1)
    createDataPropertyOrThrow call result (← toPropertyKey call key) value
    i := i + 1
  pure (.object result)

/-- FromPropertyDescriptor (§6.2.6.4). Only present fields are created, in specification order. -/
def fromPropertyDescriptor (call : CallFn) (desc : Option Descriptor) : M Value := do
  let some d := desc | return .undefined
  let obj ← allocOrdinary
  if let some value := d.value then createDataPropertyOrThrow call obj (ofString "value") value
  if let some writable := d.writable then
    createDataPropertyOrThrow call obj (ofString "writable") (.bool writable)
  if let some getter := d.get then createDataPropertyOrThrow call obj (ofString "get") getter
  if let some setter := d.set then createDataPropertyOrThrow call obj (ofString "set") setter
  if let some enumerable := d.enumerable then
    createDataPropertyOrThrow call obj (ofString "enumerable") (.bool enumerable)
  if let some configurable := d.configurable then
    createDataPropertyOrThrow call obj (ofString "configurable") (.bool configurable)
  pure (.object obj)

/-- ToPropertyDescriptor (§6.2.6.5), including inherited fields and observable field order. -/
def toPropertyDescriptor (call : CallFn) (value : Value) : M Descriptor := do
  let .object obj := value | throwError .type "Property description must be an object"
  let mut d : Descriptor := {}
  if ← hasProperty obj (ofString "enumerable") then
    d := { d with enumerable := some (toBoolean (← getProp call obj (ofString "enumerable"))) }
  if ← hasProperty obj (ofString "configurable") then
    d := { d with configurable := some (toBoolean (← getProp call obj (ofString "configurable"))) }
  if ← hasProperty obj (ofString "value") then
    d := { d with value := some (← getProp call obj (ofString "value")) }
  if ← hasProperty obj (ofString "writable") then
    d := { d with writable := some (toBoolean (← getProp call obj (ofString "writable"))) }
  if ← hasProperty obj (ofString "get") then
    let getter ← getProp call obj (ofString "get")
    unless getter == .undefined || (← isCallable getter) do
      throwError .type "Getter must be a function"
    d := { d with get := some getter }
  if ← hasProperty obj (ofString "set") then
    let setter ← getProp call obj (ofString "set")
    unless setter == .undefined || (← isCallable setter) do
      throwError .type "Setter must be a function"
    d := { d with set := some setter }
  if d.isAccessor && d.isData then throwError .type "Invalid property descriptor"
  pure d

/-- Object.getOwnPropertyDescriptor (§20.1.2.8). -/
def getOwnPropertyDescriptor (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let obj ← toObject (arg args 0)
  let key ← toPropertyKey call (arg args 1)
  fromPropertyDescriptor call ((← getOwnProperty? obj key).map Property.toDescriptor)

/-- Object.getOwnPropertyDescriptors (§20.1.2.9). -/
def getOwnPropertyDescriptors (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let obj ← toObject (arg args 0)
  let keys ← ownPropertyKeys obj
  let result ← allocOrdinary
  for key in keys do
    let desc ← fromPropertyDescriptor call ((← getOwnProperty? obj key).map Property.toDescriptor)
    unless desc == .undefined do createDataPropertyOrThrow call result key desc
  if let some p := (← getObj obj).iteratorProperty then
    let desc ← fromPropertyDescriptor call (some p.toDescriptor)
    unless ← defineIteratorProperty result (.ofValue desc) do throwError .type "Cannot define iterator descriptor"
  pure (.object result)

/-- Object.defineProperty (§20.1.2.4). -/
def defineProperty (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .object obj := arg args 0 | throwError .type "Object.defineProperty requires an object"
  let key ← toPropertyKey call (arg args 1)
  let desc ← toPropertyDescriptor call (arg args 2)
  definePropertyOrThrow call obj key desc
  pure (.object obj)

/-- ObjectDefineProperties (§20.1.2.3.1): convert every enumerable descriptor before defining any. -/
def objectDefineProperties (call : CallFn) (obj : Loc) (properties : Value) : M Unit := do
  let props ← toObject properties
  let keys ← enumerationKeys props
  let hasIterator := (← getObj props).iteratorProperty.isSome
  let mut descriptors := []
  for key in keys do
    if (← getOwnProperty? props key).any (·.enumerable) then
      let desc ← toPropertyDescriptor call (← getProp call props key)
      descriptors := descriptors ++ [(key, desc)]
  let iteratorProperty := (← getObj props).iteratorProperty
  let iteratorDesc ← match iteratorProperty with
    | some p =>
      if hasIterator && p.enumerable then do
        let value ← propertyValue call (some p) (.object props)
        pure (some (← toPropertyDescriptor call value))
      else pure none
    | none => pure none
  for (key, desc) in descriptors do definePropertyOrThrow call obj key desc
  if let some desc := iteratorDesc then
    unless ← defineIteratorProperty obj desc do throwError .type "Cannot define iterator property"

/-- Object.defineProperties (§20.1.2.3). -/
def defineProperties (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .object obj := arg args 0 | throwError .type "Object.defineProperties requires an object"
  objectDefineProperties call obj (arg args 1)
  pure (.object obj)

/-- Object.getOwnPropertyNames (§20.1.2.10), GetOwnPropertyKeys (§20.1.2.11.1), string keys. -/
def getOwnPropertyNames (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let obj ← toObject (arg args 0)
  pure (.object (← allocArray ((← ownPropertyKeys obj).map Value.string)))

/-- Object.is (§20.1.2.15). -/
def is (_ : CallFn) (_ : Value) (args : List Value) : M Value :=
  pure (.bool (Value.sameValue (arg args 0) (arg args 1)))

/-- Object.isExtensible (§20.1.2.16). -/
def isExtensible (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .object obj := arg args 0 | return .bool false
  pure (.bool (← getObj obj).extensible)

/-- Object.preventExtensions (§20.1.2.20), [[PreventExtensions]] (§10.1.4.1). -/
def preventExtensions (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let value := arg args 0
  let .object obj := value | return value
  modifyObj obj fun o => { o with extensible := false }
  pure value

/-- Object.freeze (§20.1.2.6), Object.seal (§20.1.2.22), SetIntegrityLevel (§7.3.15). -/
def setIntegrityLevel (frozen : Bool) (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let value := arg args 0
  let .object obj := value | return value
  modifyObj obj fun o => { o with extensible := false }
  let keys ← ownPropertyKeys obj
  for key in keys do
    if !frozen then definePropertyOrThrow call obj key { configurable := some false }
    else if let some prop ← getOwnProperty? obj key then
      let desc : Descriptor := match prop with
        | .accessor .. => { configurable := some false }
        | .data .. => { configurable := some false, writable := some false }
      definePropertyOrThrow call obj key desc
  if let some p := (← getObj obj).iteratorProperty then
    let desc : Descriptor := match p with
      | .data .. => { configurable := some false, writable := if frozen then some false else none }
      | .accessor .. => { configurable := some false }
    unless ← defineIteratorProperty obj desc do throwError .type "Cannot set iterator integrity"
  pure value

/-- Object.isFrozen (§20.1.2.17), Object.isSealed (§20.1.2.18), TestIntegrityLevel (§7.3.16). -/
def testIntegrityLevel (frozen : Bool) (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .object obj := arg args 0 | return .bool true
  if (← getObj obj).extensible then return .bool false
  for key in ← ownPropertyKeys obj do
    if let some prop ← getOwnProperty? obj key then
      if prop.configurable then return .bool false
      if frozen && (prop matches .data _ true _ _) then return .bool false
  if let some p := (← getObj obj).iteratorProperty then
    if p.configurable then return .bool false
    if frozen && (p matches .data _ true _ _) then return .bool false
  pure (.bool true)

/-- Object.hasOwn (§20.1.2.14). -/
def hasOwn (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let obj ← toObject (arg args 0)
  let key ← toPropertyKey call (arg args 1)
  pure (.bool (← getOwnProperty? obj key).isSome)

/-- Object.setPrototypeOf (§20.1.2.23). -/
def setPrototypeOf (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let value := arg args 0
  if value == .undefined || value == .null then throwError .type "Cannot convert null or undefined"
  let proto ← match arg args 1 with
    | .null => pure none
    | .object l => pure (some l)
    | _ => throwError .type "Object prototype must be an object or null"
  let .object obj := value | return value
  unless ← JS.setPrototypeOf obj proto do throwError .type "Cannot set prototype"
  pure value

/-- Object.prototype.__proto__ getter (§20.1.3.8.1). -/
def getProto (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  let obj ← toObject this
  pure ((← getObj obj).proto.map Value.object |>.getD .null)

/-- Object.prototype.__proto__ setter (§20.1.3.8.2). -/
def setProto (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  if this == .undefined || this == .null then throwError .type "Cannot convert null or undefined"
  let proto ← match arg args 0 with
    | .null => pure none
    | .object l => pure (some l)
    | _ => return .undefined
  let .object obj := this | return .undefined
  unless ← JS.setPrototypeOf obj proto do throwError .type "Cannot set prototype"
  pure .undefined

/-- Object.getPrototypeOf (§20.1.2.12). -/
def getPrototypeOf (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let o ← toObject (arg args 0)
  pure ((← getObj o).proto.map Value.object |>.getD .null)

/-- Object.create (§20.1.2.2). -/
def create (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let proto ← match arg args 0 with
    | .null => pure none
    | .object l => pure (some l)
    | _ => throwError .type "Object prototype may only be an Object or null"
  let o ← allocObj { kind := .ordinary, proto }
  unless arg args 1 == .undefined do objectDefineProperties call o (arg args 1)
  pure (.object o)

/-- Object.prototype.hasOwnProperty (§20.1.3.2) and propertyIsEnumerable (§20.1.3.4). -/
def ownTest (enumerableOnly : Bool) (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let key ← toPropertyKey call (arg args 0)
  let o ← toObject this
  let p ← getOwnProperty? o key
  if p.isNone && (← getObj o).unmodelled.contains key then
    unsupported "an unmodelled own property descriptor"
  pure (.bool (p.any fun p => !enumerableOnly || p.enumerable))

/-- Get(O, @@toStringTag) for the objects of the subset, whose only @@toStringTag properties
are the intrinsics' own ones. -/
def stringTag? (l : Loc) : M (Option JSString) := do
  let mut cur := l
  for _ in [0:(← get).objs.size + 1] do
    let o ← getObj cur
    if let some t := o.toStringTag then return some t
    match o.proto with
    | some p => cur := p
    | none => return none
  unsupported "a cyclic prototype chain"

/-- Object.prototype.toString (§20.1.3.6). -/
def toString (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  if let .object l := this then
    if let some t ← stringTag? l then
      return .string (ofString "[object " ++ t ++ ofString "]")
  let tag ← match this with
    | .undefined => pure "Undefined"
    | .null => pure "Null"
    | .bool _ => pure "Boolean"
    | .number _ => pure "Number"
    | .string _ => pure "String"
    | .object l => do
      let i ← intrinsics
      if l == i.numberPrototype then pure "Number"
      else if l == i.booleanPrototype then pure "Boolean"
      else pure <| match (← getObj l).kind with
        | .array .. => "Array"
        | .arguments => "Arguments"
        | .closure _ | .builtin _ => "Function"
        | .error => "Error"
        | .stringWrapper _ => "String"
        | _ => "Object"
  pure (.string (ofString ("[object " ++ tag ++ "]")))

/-- Object.prototype.valueOf (§20.1.3.7). -/
def valueOf (_ : CallFn) (this : Value) (_ : List Value) : M Value := do
  pure (.object (← toObject this))

/-- Object.prototype.isPrototypeOf (§20.1.3.3). -/
def isPrototypeOf (_ : CallFn) (this : Value) (args : List Value) : M Value := do
  let .object value := arg args 0 | return .bool false
  let o ← toObject this
  let mut current := (← getObj value).proto
  for _ in [0:(← get).objs.size + 1] do
    let some p := current | return .bool false
    if p == o then return .bool true
    current := (← getObj p).proto
  unsupported "a cyclic prototype chain"

def methods : List (String × Nat × (CallFn → Value → List Value → M Value)) :=
  [("hasOwnProperty", 1, ownTest false), ("propertyIsEnumerable", 1, ownTest true),
   ("toString", 0, toString), ("valueOf", 0, valueOf), ("isPrototypeOf", 1, isPrototypeOf)]

def statics : List (String × Nat × (CallFn → Value → List Value → M Value)) :=
  [("keys", 1, enumerable "keys"), ("values", 1, enumerable "values"),
   ("entries", 1, enumerable "entries"), ("assign", 2, assign), ("fromEntries", 1, fromEntries),
   ("freeze", 1, setIntegrityLevel true), ("isFrozen", 1, testIntegrityLevel true), ("getPrototypeOf", 1, getPrototypeOf),
   ("create", 2, create), ("getOwnPropertyDescriptor", 2, getOwnPropertyDescriptor),
   ("getOwnPropertyDescriptors", 1, getOwnPropertyDescriptors), ("defineProperty", 3, defineProperty),
   ("defineProperties", 2, defineProperties), ("getOwnPropertyNames", 1, getOwnPropertyNames),
   ("is", 2, is), ("isExtensible", 1, isExtensible), ("preventExtensions", 1, preventExtensions),
   ("seal", 1, setIntegrityLevel false), ("isSealed", 1, testIntegrityLevel false),
   ("hasOwn", 2, hasOwn), ("setPrototypeOf", 2, setPrototypeOf)]

/-- Object built-ins (§20.1) and %ThrowTypeError% (§10.2.4.1), whose [[Call]] throws a TypeError. -/
def builtins : List Builtin :=
  [{ name := "Object", call := constructor,
     construct := some fun call args newTarget => do
       -- Step 1: a NewTarget other than Object itself, as `super(…)` in a subclass passes it.
       if (← getObj newTarget).kind matches .builtin "Object" then constructor call .undefined args
       else
         let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).objectPrototype
         pure (.object (← ordinaryObjectCreate (some proto))) }] ++
  [{ name := "Object.prototype.get __proto__", call := getProto },
   { name := "Object.prototype.set __proto__", call := setProto },
   { name := "%ThrowTypeError%", call := fun _ _ _ => throwError .type "Restricted property" }] ++
  methods.map (fun (name, _, call) => { name := "Object.prototype." ++ name, call }) ++
  statics.map (fun (name, _, call) => { name := "Object." ++ name, call })

/-- Installs Object (§20.1) and its prototype methods. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).objectPrototype
  let ctor ← makeConstructor "Object" "Object" 1 proto
  declareGlobal global "Object" (.object ctor)
  for (name, len, _) in statics do defineMethod ctor name ("Object." ++ name) len
  for (name, len, _) in methods do defineMethod proto name ("Object.prototype." ++ name) len
  let getter ← makeBuiltinFunction "Object.prototype.get __proto__" "get __proto__" 0
  let setter ← makeBuiltinFunction "Object.prototype.set __proto__" "set __proto__" 1
  modifyObj proto fun obj => { obj with props := obj.props ++
    [(ofString "__proto__", .accessor (.object getter) (.object setter) false true)] }

end JS.Builtins.Object
