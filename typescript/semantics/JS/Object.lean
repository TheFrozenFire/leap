import JS.Value
import JS.Number
import JS.String

/-!
# Objects

The internal methods of the objects in the subset (§10.1 ordinary objects, §10.4.2 Array exotic
objects, §10.4.3 String exotic objects), for data properties only. None of them runs JavaScript
code.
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
      | some (some v) => some { value := v }
      | _ => none
    | none =>
      if k = lengthKey then
        some { value := .number (.ofNat elems.size), enumerable := false, configurable := false }
      else o.props.lookup k
  | .stringWrapper s =>
    match k.isArrayIndex?.bind s.codeUnitAt? with
    | some c => some { value := .string (.ofCodeUnit c), writable := false, configurable := false }
    | none =>
      if k = lengthKey then
        some { value := .number (.ofNat s.length), writable := false, enumerable := false,
               configurable := false }
      else o.props.lookup k
  | _ => o.props.lookup k

def getOwnProperty? (l : Loc) (k : JSString) : M (Option Property) := do
  let o ← getObj l
  pure (o.ownProperty? k)

/-- Finds a property along the prototype chain from `l`. Chains in the subset are acyclic, as
[[SetPrototypeOf]] is not in it; a chain longer than the store is reported as unsupported. -/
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

/-- [[Get]] for an object without accessors (OrdinaryGet, §10.1.8.1). -/
def getProp (l : Loc) (k : JSString) : M Value := do
  match ← findProperty? l k with
  | some p => pure p.value
  | none => pure .undefined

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

/-- A property descriptor for [[DefineOwnProperty]]: either only a new value (as [[Set]]
passes it), or a complete data descriptor (as CreateDataProperty passes it). -/
inductive Descriptor where
  | value (v : Value)
  | full (p : Property)

/-- ValidateAndApplyPropertyDescriptor (§10.1.6.3) for data properties: the property list after
the definition, or `none` when the definition is rejected. -/
def applyDescriptor (props : List (JSString × Property)) (extensible : Bool) (k : JSString)
    (current : Option Property) (d : Descriptor) : Option (List (JSString × Property)) :=
  let replace (p : Property) := props.map fun (k', p') => if k' = k then (k', p) else (k', p')
  let added (p : Property) := if extensible then some (props ++ [(k, p)]) else none
  match current, d with
  | none, .value v =>
    added { value := v, writable := false, enumerable := false, configurable := false }
  | none, .full p => added p
  | some c, .value v =>
    if c.writable then some (replace { c with value := v })
    else if Value.sameValue c.value v then some props else none
  | some c, .full p =>
    if c.configurable then some (replace p)
    else if p.configurable || p.enumerable != c.enumerable then none
    else if !c.writable && (p.writable || !Value.sameValue c.value p.value) then none
    else some (replace p)

/-- The new elements of an array whose element `i` is set to `v`, holes filling any gap. -/
def setElem (elems : Array (Option Value)) (i : Nat) (v : Value) : Array (Option Value) :=
  if i < elems.size then elems.set! i (some v)
  else (elems ++ Array.replicate (i - elems.size) none).push (some v)

/-- ArraySetLength (§10.4.2.4), for a Number value. -/
def arraySetLength (l : Loc) (o : Obj) (elems : Array (Option Value)) (v : Value) : M Bool := do
  let .number n := v | unsupported "setting an array's length to a non-Number"
  let newLen := Number.toUint32Nat n
  if !Number.equal (.ofNat newLen) n then throwError .range "Invalid array length"
  let elems := if newLen ≤ elems.size then elems.extract 0 newLen
    else elems ++ Array.replicate (newLen - elems.size) none
  setObj l { o with kind := .array elems }
  pure true

/-- Applies a definition to an ordinary own property list. -/
def defineInProps (l : Loc) (o : Obj) (k : JSString) (d : Descriptor) : M Bool := do
  match applyDescriptor o.props o.extensible k (o.props.lookup k) d with
  | some props => setObj l { o with props }; pure true
  | none => pure false

def Descriptor.value! : Descriptor → Value
  | .value v => v
  | .full p => p.value

/-- [[DefineOwnProperty]] (§10.1.6, §10.4.2.1, §10.4.3.2). On arrays, an element may only be
defined as an ordinary writable, enumerable, configurable data property, and `length` only set
to a Number; other definitions there are reported as unsupported. The index properties and
`length` of a string wrapper are not writable. -/
def defineOwnProperty (l : Loc) (k : JSString) (d : Descriptor) : M Bool := do
  let o ← getObj l
  match o.kind with
  | .array elems =>
    match k.isArrayIndex? with
    | some i =>
      if let .full p := d then
        unless p.writable && p.enumerable && p.configurable do
          unsupported "a non-default attribute on an array element"
      if i ≥ elems.size && !o.extensible then return false
      setObj l { o with kind := .array (setElem elems i d.value!) }
      pure true
    | none =>
      if k = lengthKey then arraySetLength l o elems d.value!
      else defineInProps l o k d
  | .stringWrapper _ =>
    match o.ownProperty? k, o.props.lookup k with
    | some c, none =>
      pure <| match d with
        | .value v => Value.sameValue c.value v
        | .full p => Value.sameValue c.value p.value && !p.writable && !p.configurable &&
            p.enumerable == c.enumerable
    | _, _ => defineInProps l o k d
  | _ => defineInProps l o k d

/-- CreateDataProperty (§7.3.5). -/
def createDataProperty (l : Loc) (k : JSString) (v : Value) : M Bool :=
  defineOwnProperty l k (.full { value := v })

/-- CreateDataPropertyOrThrow (§7.3.7). -/
def createDataPropertyOrThrow (l : Loc) (k : JSString) (v : Value) : M Unit := do
  unless ← createDataProperty l k v do throwError .type "Cannot define property"

/-- [[Set]] for objects without accessors (OrdinarySet, §10.1.9.2): whether the assignment
succeeded. -/
def setProp (l : Loc) (k : JSString) (v : Value) (receiver : Value) : M Bool := do
  let inherited ← findProperty? l k
  if let some p := inherited then
    if !p.writable then return false
  match receiver with
  | .object r =>
    match ← getOwnProperty? r k with
    | some existing =>
      if !existing.writable then return false
      defineOwnProperty r k (.value v)
    | none => createDataProperty r k v
  | _ => pure false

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

def allocOrdinary : M Loc := do
  allocObj { kind := .ordinary, proto := some (← intrinsics).objectPrototype }

/-- CreateArrayFromList (§7.3.17). -/
def allocArray (vals : List Value) : M Loc := do
  allocObj { kind := .array (vals.map some).toArray, proto := some (← intrinsics).arrayPrototype }

end JS
