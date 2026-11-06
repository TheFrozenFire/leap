import JS.Value
import JS.Number
import JS.String

/-!
# Objects

The internal methods of the objects in the subset (§10.1 ordinary objects, §10.4.2 Array exotic
objects, §10.4.3 String exotic objects). [[Get]] and [[Set]] call the getter or setter of an
accessor property, so they take the call operation as a parameter.
-/

namespace JS

open JSString (ofString)

def lengthKey : JSString := ofString "length"

/-- SameValue (§7.2.10). -/
def Value.sameValue : Value → Value → Bool
  | .number x, .number y => Number.sameValue x y
  | x, y => x == y

/-- A String value of one code unit. -/
def JSString.ofCodeUnit (c : UInt16) : JSString := ⟨[c]⟩

/-- [[GetOwnProperty]] (§10.1.5.1, §10.4.2, §10.4.3.1). The array-index properties of an array
are its elements; those of a string wrapper are its code units. -/
def Obj.ownProperty? (o : Obj) (k : JSString) : Option Property :=
  match o.kind with
  | .array length writable =>
    if k = lengthKey then
      some (.data (.number (.ofNat length)) writable false false)
    else o.props.lookup k
  | .stringWrapper s =>
    match k.isArrayIndex?.bind s.codeUnitAt? with
    | some c => some (.data (.string (.ofCodeUnit c)) (writable := false) (configurable := false))
    | none =>
      if k = lengthKey then
        some (.data (.number (.ofNat s.length)) false false false)
      else o.props.lookup k
  | _ => o.props.lookup k

def getOwnProperty? (l : Loc) (k : JSString) : M (Option Property) := do
  let o ← getObj l
  if o.unmodelled.contains k then unsupported s!"the built-in property {k.toString}"
  pure (o.ownProperty? k)

/-- Finds a property along the prototype chain from `l`, as [[Get]], [[Set]] and [[HasProperty]]
of the objects in the subset do (§10.1.7.1, §10.1.8.1, §10.1.9.1). OrdinarySetPrototypeOf preserves acyclicity; a chain longer than the store is reported as
unsupported. -/
def findProperty? (l : Loc) (k : JSString) : M (Option Property) := do
  let mut cur := l
  for _ in [0:(← get).objs.size + 1] do
    let o ← getObj cur
    match o.ownProperty? k with
    | some p => return some p
    | none =>
      if o.unmodelled.contains k then unsupported s!"the built-in property {k.toString}"
      match o.proto with
      | some p => cur := p
      | none => return none
  unsupported "a cyclic prototype chain"

/-- The value of a property found on a prototype chain (OrdinaryGet, §10.1.8.1, steps 3 to 7):
an accessor property's getter is called with the receiver. -/
def propertyValue (call : CallFn) (p : Option Property) (receiver : Value) : M Value :=
  match p with
  | none => pure .undefined
  | some (.data v ..) => pure v
  | some (.accessor getter ..) =>
    if getter matches .undefined then pure .undefined else call getter receiver []

/-- [[Get]] (OrdinaryGet, §10.1.8.1). -/
def objGet (call : CallFn) (l : Loc) (k : JSString) (receiver : Value) : M Value := do
  propertyValue call (← findProperty? l k) receiver

/-- Get (§7.3.2). -/
def getProp (call : CallFn) (l : Loc) (k : JSString) : M Value :=
  objGet call l k (.object l)

/-- The native error constructors' prototypes. -/
def errorPrototype (kind : ErrorKind) : M Loc := do
  let i ← intrinsics
  pure <| match kind with
    | .type => i.typeErrorPrototype
    | .range => i.rangeErrorPrototype
    | .reference => i.referenceErrorPrototype
    | .syntax => i.syntaxErrorPrototype

/-- Throws a new native error of the given kind. The specification leaves the message
implementation-defined, so the error's own `message` is unmodelled, as is the own `stack`
property V8 gives error objects; `msg` describes the error for readers of the semantics. -/
def throwError (kind : ErrorKind) (msg : String) : M α := do
  let _ := msg
  let proto ← errorPrototype kind
  let l ← allocObj { kind := .error, proto := some proto,
                     unmodelled := [ofString "message", ofString "stack"] }
  throw (.throw (.object l))

/-- A Property Descriptor (§6.2.6): the attributes it has fields for. -/
structure Descriptor where
  value : Option Value := none
  writable : Option Bool := none
  get : Option Value := none
  set : Option Value := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving Inhabited

/-- IsAccessorDescriptor (§6.2.6.1). -/
def Descriptor.isAccessor (d : Descriptor) : Bool := d.get.isSome || d.set.isSome

/-- IsDataDescriptor (§6.2.6.2). -/
def Descriptor.isData (d : Descriptor) : Bool := d.value.isSome || d.writable.isSome

/-- The fully populated descriptor of a property. -/
def Property.toDescriptor : Property → Descriptor
  | .data v w e c => { value := some v, writable := some w, enumerable := some e, configurable := some c }
  | .accessor g s e c => { get := some g, set := some s, enumerable := some e, configurable := some c }

/-- The descriptor CreateDataProperty passes (§7.3.5): a writable, enumerable, configurable data
property with the value. -/
def Descriptor.ofValue (v : Value) : Descriptor := (Property.data v).toDescriptor

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for a property `current` of an object with
the given extensibility: the property after the definition, or `none` when the definition is
rejected. With `current = none` and a result, the property is created. -/
def validateAndApply (extensible : Bool) (d : Descriptor) : Option Property → Option Property
  | none =>
    -- Step 2.
    if !extensible then none
    else if d.isAccessor then
      some (.accessor (d.get.getD .undefined) (d.set.getD .undefined) (d.enumerable.getD false)
        (d.configurable.getD false))
    else
      some (.data (d.value.getD .undefined) (d.writable.getD false) (d.enumerable.getD false)
        (d.configurable.getD false))
  | some current => Id.run do
    -- Step 5.
    if !current.configurable then
      if d.configurable == some true then return none
      if let some e := d.enumerable then
        if e != current.enumerable then return none
      let generic := !d.isAccessor && !d.isData
      let currentIsAccessor := current matches .accessor ..
      if !generic && d.isAccessor != currentIsAccessor then return none
      match current with
      | .accessor g s _ _ =>
        if let some g' := d.get then
          if !Value.sameValue g' g then return none
        if let some s' := d.set then
          if !Value.sameValue s' s then return none
      | .data v w _ _ =>
        if !w then
          if d.writable == some true then return none
          if let some v' := d.value then
            if !Value.sameValue v' v then return none
    -- Step 6.
    match current with
    | .data v w e c =>
      if d.isAccessor then
        some (.accessor (d.get.getD .undefined) (d.set.getD .undefined) (d.enumerable.getD e)
          (d.configurable.getD c))
      else
        some (.data (d.value.getD v) (d.writable.getD w) (d.enumerable.getD e) (d.configurable.getD c))
    | .accessor g s e c =>
      if d.isData then
        some (.data (d.value.getD .undefined) (d.writable.getD false) (d.enumerable.getD e)
          (d.configurable.getD c))
      else
        some (.accessor (d.get.getD g) (d.set.getD s) (d.enumerable.getD e) (d.configurable.getD c))

/-- IsCallable (§7.2.3). -/
def isCallable : Value → M Bool
  | .object l => do
    match (← getObj l).kind with
    | .closure _ | .builtin _ => pure true
    | _ => pure false
  | _ => pure false

inductive Hint where
  | string | number
  deriving DecidableEq

def isPrimitive : Value → Bool
  | .object _ => false
  | _ => true

/-- OrdinaryToPrimitive (§7.1.1.1). -/
def ordinaryToPrimitive (call : CallFn) (l : Loc) (hint : Hint) : M Value := do
  let names := if hint = .string then ["toString", "valueOf"] else ["valueOf", "toString"]
  for name in names do
    let method ← getProp call l (ofString name)
    if ← isCallable method then
      let result ← call method (.object l) []
      if isPrimitive result then return result
  throwError .type "Cannot convert object to primitive value"

/-- ToPrimitive (§7.1.1). Objects in the subset have no @@toPrimitive method; the default hint
behaves as `number`. -/
def toPrimitive (call : CallFn) (v : Value) (hint : Hint := .number) : M Value :=
  match v with
  | .object l => ordinaryToPrimitive call l hint
  | _ => pure v

/-- ToNumber (§7.1.4). -/
def toNumber (call : CallFn) (v : Value) : M Number := do
  match v with
  | .undefined => pure .nan
  | .null => pure .posZero
  | .bool b => pure (if b then .ofNat 1 else .posZero)
  | .number n => pure n
  | .string s => pure (Number.stringToNumber s)
  | .object _ =>
    let p ← toPrimitive call v .number
    match p with
    | .object _ => throwError .type "Cannot convert object to primitive value"
    | .undefined => pure .nan
    | .null => pure .posZero
    | .bool b => pure (if b then .ofNat 1 else .posZero)
    | .number n => pure n
    | .string s => pure (Number.stringToNumber s)

/-- ArraySetLength (§10.4.2.4). Conversion precedes reading the old length; truncation
removes indices in descending order and restores length after a non-configurable element. -/
def arraySetLength (call : CallFn) (l : Loc) (d : Descriptor) : M Bool := do
  let mut d := d
  if let some v := d.value then
    let newLen := Number.toUint32Nat (← toNumber call v)
    let numberLen ← toNumber call v
    unless Number.equal (.ofNat newLen) numberLen do throwError .range "Invalid array length"
    d := { d with value := some (.number (.ofNat newLen)) }
  let o ← getObj l
  let .array oldLen writable := o.kind | unsupported "ArraySetLength on a non-array"
  let current : Property := .data (.number (.ofNat oldLen)) writable false false
  let some (.data value newWritable _ _) := validateAndApply o.extensible d (some current)
    | return false
  let .number n := value | unsupported "a non-numeric array length descriptor"
  let newLen := Number.toUint32Nat n
  if newLen ≥ oldLen then
    setObj l { o with kind := .array newLen newWritable }
    return true
  if !writable then return false
  -- Steps 12 to 19: defer making length non-writable until deletion finishes.
  setObj l { o with kind := .array newLen true }
  let keys := (o.props.filterMap fun (k, _) => k.isArrayIndex?).mergeSort (· ≥ ·)
  for index in keys do
    if index ≥ newLen then
      let obj ← getObj l
      let key := JSString.ofNat index
      if (obj.props.lookup key).any (! ·.configurable) then
        setObj l { obj with kind := .array (index + 1) newWritable }
        return false
      setObj l { obj with props := obj.props.filter (·.1 != key) }
  modifyObj l fun obj => { obj with kind := .array newLen newWritable }
  pure true

/-- OrdinaryDefineOwnProperty (§10.1.6.1) on an object's own property list. -/
def defineInProps (l : Loc) (o : Obj) (k : JSString) (d : Descriptor) : M Bool := do
  let current := o.props.lookup k
  match validateAndApply o.extensible d current with
  | none => pure false
  | some p =>
    let props := match current with
      | some _ => o.props.map fun (k', p') => if k' = k then (k', p) else (k', p')
      | none => o.props ++ [(k, p)]
    setObj l { o with props }
    pure true

/-- [[DefineOwnProperty]] (§10.1.6, §10.4.2.1, §10.4.3.2). -/
def defineOwnProperty (call : CallFn) (l : Loc) (k : JSString) (d : Descriptor) : M Bool := do
  let o ← getObj l
  if o.unmodelled.contains k then unsupported "defining an unmodelled own property"
  match o.kind with
  | .array length writable =>
    if k = lengthKey then return ← arraySetLength call l d
    match k.isArrayIndex? with
    | some index =>
      if index ≥ length && !writable then return false
      unless ← defineInProps l o k d do return false
      if index ≥ length then
        modifyObj l fun obj => { obj with kind := .array (index + 1) writable }
      pure true
    | none => defineInProps l o k d
  | .stringWrapper _ =>
    match o.ownProperty? k, o.props.lookup k with
    | some c, none => pure (validateAndApply o.extensible d (some c)).isSome
    | _, _ => defineInProps l o k d
  | _ => defineInProps l o k d

/-- DefinePropertyOrThrow (§7.3.8). -/
def definePropertyOrThrow (call : CallFn) (l : Loc) (k : JSString) (d : Descriptor) : M Unit := do
  unless ← defineOwnProperty call l k d do throwError .type "Cannot redefine property"

/-- CreateDataProperty (§7.3.5). -/
def createDataProperty (call : CallFn) (l : Loc) (k : JSString) (v : Value) : M Bool :=
  defineOwnProperty call l k (.ofValue v)

/-- CreateDataPropertyOrThrow (§7.3.7). -/
def createDataPropertyOrThrow (call : CallFn) (l : Loc) (k : JSString) (v : Value) : M Unit := do
  unless ← createDataProperty call l k v do throwError .type "Cannot define property"

/-- OrdinarySetWithOwnDescriptor (§10.1.9.2), with the property that [[Set]] found along the
prototype chain (step 1: `none` when there is none). -/
def setWithOwnDescriptor (call : CallFn) (k : JSString) (v : Value) (receiver : Value)
    (ownDesc : Option Property) : M Bool := do
  match ownDesc.getD (.data .undefined) with
  | .data _ writable _ _ =>
    -- Step 2.
    if !writable then return false
    let .object r := receiver | return false
    match ← getOwnProperty? r k with
    | some (.accessor ..) => pure false
    | some (.data _ false _ _) => pure false
    | some _ => defineOwnProperty call r k { value := some v }
    | none => createDataProperty call r k v
  | .accessor _ setter _ _ =>
    -- Steps 3 to 7.
    if setter matches .undefined then return false
    let _ ← call setter receiver [v]
    pure true

/-- [[Set]] (OrdinarySet, §10.1.9.1): whether the assignment succeeded. -/
def objSet (call : CallFn) (l : Loc) (k : JSString) (v : Value) (receiver : Value) : M Bool := do
  setWithOwnDescriptor call k v receiver (← findProperty? l k)

/-- Whether a property key is an array index (§6.1.7), for ordering keys. -/
def isIndexKey (k : JSString) : Bool := k.isArrayIndex?.isSome

/-- The string-key snapshot for enumerable-property algorithms (§10.1.11.1, §10.4.3.3):
array indices in ascending order, then other keys in creation order. Unmodelled own properties
are non-enumerable; the implicit @@iterator key is stored separately. -/
def enumerationKeys (l : Loc) : M (List JSString) := do
  let o ← getObj l
  let indexed := o.props.filter (isIndexKey ·.1)
  let sortedIndexed := (indexed.map (·.1)).mergeSort fun a b =>
    a.isArrayIndex?.getD 0 ≤ b.isArrayIndex?.getD 0
  let others := (o.props.filter (!isIndexKey ·.1)).map (·.1)
  match o.kind with
  | .array .. => pure (sortedIndexed ++ [lengthKey] ++ others)
  | .stringWrapper s =>
    pure ((List.range s.length).map JSString.ofNat ++ sortedIndexed ++ [lengthKey] ++ others)
  | _ => pure (sortedIndexed ++ others)

/-- [[OwnPropertyKeys]] (§10.1.11.1), restricted to string keys. Algorithms that inspect
non-enumerable keys require all own keys to be modelled. -/
def ownPropertyKeys (l : Loc) : M (List JSString) := do
  unless (← getObj l).unmodelled.isEmpty do unsupported "unmodelled own property keys"
  enumerationKeys l

/-- GetPrototypeFromConstructor (§10.1.14): the constructor's `prototype` if it is an object,
else the intrinsic default prototype. -/
def getPrototypeFromConstructor (call : CallFn) (constructor : Loc) (intrinsicDefaultProto : Loc) :
    M Loc := do
  match ← getProp call constructor (ofString "prototype") with
  | .object p => pure p
  | _ => pure intrinsicDefaultProto

/-- OrdinaryObjectCreate (§10.1.12) with the given [[Prototype]]. -/
def ordinaryObjectCreate (proto : Option Loc) : M Loc :=
  allocObj { kind := .ordinary, proto }

def allocOrdinary : M Loc := do
  ordinaryObjectCreate (some (← intrinsics).objectPrototype)

/-- CreateArrayFromList (§7.3.17). -/
def allocArray (vals : List Value) : M Loc := do
  let props := vals.zipIdx |>.map fun (v, i) => (JSString.ofNat i, Property.data v)
  allocObj { kind := .array vals.length true, props, proto := some (← intrinsics).arrayPrototype }

/-- OrdinarySetPrototypeOf (§10.1.2.1), including the cycle check. %Object.prototype% has
ImmutablePrototypeExoticObject.[[SetPrototypeOf]] (§10.4.7.1). -/
def setPrototypeOf (l : Loc) (proto : Option Loc) : M Bool := do
  let o ← getObj l
  if o.proto == proto then return true
  if l == (← intrinsics).objectPrototype || !o.extensible then return false
  let mut current := proto
  for _ in [0:(← get).objs.size + 1] do
    match current with
    | none =>
      setObj l { o with proto }
      return true
    | some p =>
      if p == l then return false
      current := (← getObj p).proto
  unsupported "a cyclic prototype chain"

/-- CreateUnmappedArgumentsObject (§10.4.4.6). The own @@iterator property is intrinsic
%Array.prototype.values%; its descriptor participates in integrity and descriptor operations,
and GetIterator selects its indexed, live-length behavior (§23.1.5.1). -/
def createUnmappedArgumentsObject (args : List Value) : M Loc := do
  let i ← intrinsics
  let indexed := args.zipIdx |>.map fun (v, n) => (JSString.ofNat n, Property.data v)
  allocObj {
    kind := .arguments, proto := some i.objectPrototype, props :=
      [(lengthKey, .data (.number (.ofNat args.length)) true false true)] ++ indexed ++
      [(ofString "callee", .accessor (.object i.throwTypeError) (.object i.throwTypeError) false false)],
    iteratorProperty := some (.data (.object i.arrayValues) true false true) }

/-- OrdinaryDefineOwnProperty (§10.1.6.1) for the subset's implicit @@iterator key. -/
def defineIteratorProperty (l : Loc) (d : Descriptor) : M Bool := do
  let o ← getObj l
  let some p := validateAndApply o.extensible d o.iteratorProperty | return false
  setObj l { o with iteratorProperty := some p }
  pure true

/-- OrdinaryGet (§10.1.8.1) for the subset's implicit @@iterator key. -/
def findIteratorProperty? (l : Loc) : M (Option Property) := do
  let mut current := some l
  for _ in [0:(← get).objs.size + 1] do
    let some p := current | return none
    let obj ← getObj p
    if let some property := obj.iteratorProperty then return some property
    current := obj.proto
  unsupported "a cyclic prototype chain"

/-- The intrinsic iterator methods expressible without Symbol values. -/
inductive IntrinsicIteratorKind where
  | absent | array | string
  deriving DecidableEq

/-- GetMethod(O, @@iterator) (§7.3.11), restricted to the intrinsic array and string methods. -/
def intrinsicIteratorKind (call : CallFn) (value : Value) : M IntrinsicIteratorKind := do
  let i ← intrinsics
  let obj ← match value with
    | .object l => pure l
    | .string _ => pure i.stringPrototype
    | .number _ => pure i.numberPrototype
    | .bool _ => pure i.booleanPrototype
    | .undefined | .null => throwError .type "Value is not iterable"
  let method ← propertyValue call (← findIteratorProperty? obj) value
  if method == .undefined || method == .null then return .absent
  unless ← isCallable method do throwError .type "Iterator method is not callable"
  if method == .object (← intrinsics).arrayValues then return .array
  if method == .object (← intrinsics).stringIterator then return .string
  unsupported "a non-intrinsic iterator method"

/-- Set (§7.3.4) for @@iterator, using OrdinarySetWithOwnDescriptor (§10.1.9.2). -/
def setIteratorProperty (call : CallFn) (l : Loc) (v : Value) : M Unit := do
  let desc := (← findIteratorProperty? l).getD (.data .undefined)
  match desc with
  | .accessor _ setter _ _ =>
    if setter == .undefined then throwError .type "Cannot set iterator property"
    let _ ← call setter (.object l) [v]
  | .data _ writable _ _ =>
    unless writable do throwError .type "Cannot set iterator property"
    let own := (← getObj l).iteratorProperty
    let d ← match own with
      | some (.accessor ..) | some (.data _ false _ _) => throwError .type "Cannot set iterator property"
      | some _ => pure { value := some v }
      | none => pure (Descriptor.ofValue v)
    unless ← defineIteratorProperty l d do throwError .type "Cannot set iterator property"

end JS
