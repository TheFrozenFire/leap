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
  match obj.kind, key.isArrayIndex? with
  | .array elems, some i =>
    setObj o { obj with kind := .array (elems.set! i none) }
  | _, _ => setObj o { obj with props := obj.props.filter (·.1 != key) }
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
  let keys ← ownPropertyKeys o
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
      for key in ← ownPropertyKeys sourceObj do
        if let some p ← getOwnProperty? sourceObj key then
          if p.enumerable then set call target key (← getProp call sourceObj key)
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
  let .array _ := (← getObj source).kind | unsupported "fromEntries on a non-array iterable"
  let mut i := 0
  repeat
    let len ← lengthOfArrayLike call source
    if i ≥ len then break
    let .object pair ← getProp call source (.ofNat i) | throwError .type "Iterator value is not an object"
    let key ← getProp call pair (.ofNat 0)
    let value ← getProp call pair (.ofNat 1)
    createDataPropertyOrThrow result (← toPropertyKey call key) value
    i := i + 1
  pure (.object result)

/-- Object.freeze (§20.1.2.6) and SetIntegrityLevel (§7.3.15). -/
def freeze (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let value := arg args 0
  let .object o := value | return value
  unless (← getObj o).unmodelled.isEmpty do
    unsupported "freezing unmodelled own property descriptors"
  match (← getObj o).kind with
  | .ordinary | .error | .closure _ | .builtin _ => pure ()
  | _ => unsupported "freezing exotic property attributes"
  modifyObj o fun obj => { obj with extensible := false }
  for key in ← ownPropertyKeys o do
    if let some p ← getOwnProperty? o key then
      let desc : Descriptor := match p with
        | .accessor .. => { configurable := some false }
        | .data .. => { configurable := some false, writable := some false }
      unless ← defineOwnProperty o key desc do throwError .type "Cannot freeze object"
  pure value

/-- Object.isFrozen (§20.1.2.17) and TestIntegrityLevel (§7.3.16). -/
def isFrozen (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .object o := arg args 0 | return .bool true
  if (← getObj o).extensible then return .bool false
  for key in ← ownPropertyKeys o do
    if let some p ← getOwnProperty? o key then
      if p.configurable || p matches .data _ true _ _ then return .bool false
  pure (.bool true)

/-- Object.getPrototypeOf (§20.1.2.12). -/
def getPrototypeOf (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let o ← toObject (arg args 0)
  pure ((← getObj o).proto.map Value.object |>.getD .null)

/-- Object.create (§20.1.2.2), without property descriptors. -/
def create (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let proto ← match arg args 0 with
    | .null => pure none
    | .object l => pure (some l)
    | _ => throwError .type "Object prototype may only be an Object or null"
  let o ← allocObj { kind := .ordinary, proto }
  unless arg args 1 == .undefined do unsupported "Object.create property descriptors"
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
        | .array _ => "Array"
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
   ("freeze", 1, freeze), ("isFrozen", 1, isFrozen), ("getPrototypeOf", 1, getPrototypeOf),
   ("create", 2, create)]

def builtins : List Builtin :=
  [{ name := "Object", call := constructor,
     construct := some fun call args newTarget => do
       -- Step 1: a NewTarget other than Object itself, as `super(…)` in a subclass passes it.
       if (← getObj newTarget).kind matches .builtin "Object" then constructor call .undefined args
       else
         let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).objectPrototype
         pure (.object (← ordinaryObjectCreate (some proto))) }] ++
  methods.map (fun (name, _, call) => { name := "Object.prototype." ++ name, call }) ++
  statics.map (fun (name, _, call) => { name := "Object." ++ name, call })

/-- Installs Object (§20.1) and its prototype methods. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).objectPrototype
  let ctor ← makeConstructor "Object" "Object" 1 proto
  declareGlobal global "Object" (.object ctor)
  for (name, len, _) in statics do defineMethod ctor name ("Object." ++ name) len
  for (name, len, _) in methods do defineMethod proto name ("Object.prototype." ++ name) len

end JS.Builtins.Object
