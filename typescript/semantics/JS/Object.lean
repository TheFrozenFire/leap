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
  | .array elems =>
    match k.isArrayIndex? with
    | some i => match elems[i]? with
      | some (some v) => some (.data v)
      | _ => none
    | none =>
      if k = lengthKey then
        some (.data (.number (.ofNat elems.size)) (enumerable := false) (configurable := false))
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
  pure (o.ownProperty? k)

/-- Finds a property along the prototype chain from `l`, as [[Get]], [[Set]] and [[HasProperty]]
of the objects in the subset do (§10.1.7.1, §10.1.8.1, §10.1.9.1). Chains in the subset are
acyclic, as [[SetPrototypeOf]] is not in it; a chain longer than the store is reported as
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
            return if Value.sameValue v' v then some current else none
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

/-- The new elements of an array whose element `i` is set to `v`, holes filling any gap. -/
def setElem (elems : Array (Option Value)) (i : Nat) (v : Value) : Array (Option Value) :=
  if i < elems.size then elems.set! i (some v)
  else (elems ++ Array.replicate (i - elems.size) none).push (some v)

/-- Whether a property is a writable, enumerable, configurable data property, the only kind of
array element the subset represents. -/
def Property.isDefaultData : Property → Bool
  | .data _ true true true => true
  | _ => false

/-- ArraySetLength (§10.4.2.4), for a Number value. The `length` of an array in the subset stays
writable; making it non-writable is reported as unsupported. -/
def arraySetLength (l : Loc) (o : Obj) (elems : Array (Option Value)) (d : Descriptor) : M Bool := do
  let current : Property := .data (.number (.ofNat elems.size)) (enumerable := false) (configurable := false)
  let keepsWritable (p : Property) : M Unit := do
    unless p matches .data _ true _ _ do unsupported "a non-writable array length"
  match d.value with
  | none =>
    -- Step 1.
    match validateAndApply o.extensible d (some current) with
    | some p => keepsWritable p; pure true
    | none => pure false
  | some v =>
    let .number n := v | unsupported "setting an array's length to a non-Number"
    -- Steps 3 to 5.
    let newLen := Number.toUint32Nat n
    if !Number.equal (.ofNat newLen) n then throwError .range "Invalid array length"
    -- Steps 6 to 19; the elements of an array in the subset are configurable, so deleting them
    -- succeeds.
    match validateAndApply o.extensible { d with value := some (.number (.ofNat newLen)) } (some current) with
    | none => pure false
    | some p =>
      keepsWritable p
      let elems := if newLen ≤ elems.size then elems.extract 0 newLen
        else elems ++ Array.replicate (newLen - elems.size) none
      setObj l { o with kind := .array elems }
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

/-- [[DefineOwnProperty]] (§10.1.6, §10.4.2.1, §10.4.3.2). An array element must remain an
ordinary writable, enumerable, configurable data property; other definitions there are reported
as unsupported. -/
def defineOwnProperty (l : Loc) (k : JSString) (d : Descriptor) : M Bool := do
  let o ← getObj l
  match o.kind with
  | .array elems =>
    if k = lengthKey then return ← arraySetLength l o elems d
    match k.isArrayIndex? with
    | some i =>
      -- The `length` of an array in the subset is writable (step 2.g).
      match validateAndApply o.extensible d (o.ownProperty? k) with
      | none => pure false
      | some p =>
        let .data v true true true := p
          | unsupported "a non-default attribute on an array element"
        setObj l { o with kind := .array (setElem elems i v) }
        pure true
    | none => defineInProps l o k d
  | .stringWrapper _ =>
    match o.ownProperty? k, o.props.lookup k with
    | some c, none => pure (validateAndApply o.extensible d (some c)).isSome
    | _, _ => defineInProps l o k d
  | _ => defineInProps l o k d

/-- DefinePropertyOrThrow (§7.3.8). -/
def definePropertyOrThrow (l : Loc) (k : JSString) (d : Descriptor) : M Unit := do
  unless ← defineOwnProperty l k d do throwError .type "Cannot redefine property"

/-- CreateDataProperty (§7.3.5). -/
def createDataProperty (l : Loc) (k : JSString) (v : Value) : M Bool :=
  defineOwnProperty l k (.ofValue v)

/-- CreateDataPropertyOrThrow (§7.3.7). -/
def createDataPropertyOrThrow (l : Loc) (k : JSString) (v : Value) : M Unit := do
  unless ← createDataProperty l k v do throwError .type "Cannot define property"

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
    | some _ => defineOwnProperty r k { value := some v }
    | none => createDataProperty r k v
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

/-- [[OwnPropertyKeys]] (§10.1.11.1, §10.4.2, §10.4.3.3): array indices in ascending order,
then the other keys in creation order. -/
def ownPropertyKeys (l : Loc) : M (List JSString) := do
  let o ← getObj l
  let indexed := o.props.filter (isIndexKey ·.1)
  let sortedIndexed := (indexed.map (·.1)).mergeSort fun a b =>
    a.isArrayIndex?.getD 0 ≤ b.isArrayIndex?.getD 0
  let others := (o.props.filter (!isIndexKey ·.1)).map (·.1)
  match o.kind with
  | .array elems =>
    let present := (List.range elems.size).filter fun i => (elems[i]?.join).isSome
    pure (present.map JSString.ofNat ++ [lengthKey] ++ others)
  | .stringWrapper s =>
    pure ((List.range s.length).map JSString.ofNat ++ sortedIndexed ++ [lengthKey] ++ others)
  | _ => pure (sortedIndexed ++ others)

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
  allocObj { kind := .array (vals.map some).toArray, proto := some (← intrinsics).arrayPrototype }

end JS
