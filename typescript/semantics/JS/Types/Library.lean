import JS.Types.Context
import JS.Realm

/-!
# Library types

The types the typing layer gives the global bindings and the methods of arrays and strings it
admits. Each is a contract on the realm's built-in (see `JS.Realm`): called with arguments of
the parameter types, it returns a value of the result type or throws, and it never reaches an
unmodelled case. Array methods that shrink an array are not admitted, so that bounds facts
survive calls.
-/

namespace JS.Types

open JSString (ofString)

/-- `(x: number) => number`, ignoring its receiver. -/
def numberFn : Ty := .fn [] .unknown [.number] none .number

def optNumber : Ty := .union [.number, .undefined]

def optString : Ty := .union [.string, .undefined]

/-- The methods of `Math` typed code may call, read-only. -/
def mathFields : List Field :=
  (["abs", "floor", "ceil", "round", "trunc", "sign", "sqrt"].map fun f => (f, ⟨true, false⟩, numberFn)) ++
    [("max", ⟨true, false⟩, .fn [] .unknown [] (some .number) .number),
     ("min", ⟨true, false⟩, .fn [] .unknown [] (some .number) .number),
     ("random", ⟨true, false⟩, .fn [] .unknown [] none .number)]

/-- The admitted callable globals and their contracts. -/
def globalFnTy : String → Option Ty
  | "Number" => some numberFn
  | "Boolean" => some (.fn ["T"] .unknown [.var "T"] none .boolean)
  | _ => none

/-- The global bindings typed code may use: their types and that they are immutable. -/
def globals : List (String × VarTy) := [
  ("Math", ⟨.object mathFields, false⟩),
  ("NaN", ⟨.number, false⟩),
  ("Infinity", ⟨.number, false⟩),
  ("Number", ⟨numberFn, false⟩),
  ("Boolean", ⟨.fn ["T"] .unknown [.var "T"] none .boolean, false⟩)]

/-- The context of a module's top level. -/
def moduleCtx : Ctx where
  vars := globals
  tvars := []
  this := .undefined
  ret := .never
  locals := []
  closureWritten := []
  jumps := []

/-- The type of a method of an array with elements of type `t`, readonly when `ro`. -/
def arrayMethod (t : Ty) (ro : Bool) : String → Option Ty
  | "push" => if ro then none else some (.fn [] (.array t false) [] (some t) .nat)
  | "slice" => some (.fn [] (.array t true) [optNumber, optNumber] none (.array t false))
  | "indexOf" => some (.fn [] (.array t true) [t, optNumber] none .number)
  | "includes" => some (.fn [] (.array t true) [t, optNumber] none .boolean)
  | _ => none

/-- The type of a method of a string. `replace` and `replaceAll` replace strings by strings; case
conversion is not admitted, since the semantics converts only ASCII strings. -/
def stringMethod : String → Option Ty
  | "slice" | "substring" => some (.fn [] .string [optNumber, optNumber] none .string)
  | "charCodeAt" => some (.fn [] .string [optNumber] none .number)
  | "indexOf" | "lastIndexOf" => some (.fn [] .string [.string, optNumber] none .number)
  | "includes" | "startsWith" | "endsWith" => some (.fn [] .string [.string, optNumber] none .boolean)
  | "charAt" => some (.fn [] .string [optNumber] none .string)
  | "codePointAt" => some (.fn [] .string [optNumber] none optNumber)
  | "at" => some (.fn [] .string [optNumber] none optString)
  | "trim" | "trimStart" | "trimEnd" => some (.fn [] .string [] none .string)
  | "padStart" | "padEnd" => some (.fn [] .string [.number, optString] none .string)
  | "repeat" => some (.fn [] .string [.number] none .string)
  | "concat" => some (.fn [] .string [] (some .string) .string)
  | "replace" | "replaceAll" => some (.fn [] .string [.string, .string] none .string)
  | _ => none

/-- The names of the admitted string methods. -/
def stringMethodNames : List String :=
  ["slice", "substring", "charCodeAt", "indexOf", "lastIndexOf", "includes", "startsWith", "endsWith",
    "charAt", "codePointAt", "at", "trim", "trimStart", "trimEnd", "padStart", "padEnd", "repeat",
    "concat", "replace", "replaceAll"]

/-- The type of a method called on a value of type `t`: a function-typed property of an object
type, or an admitted array or string method. -/
def methodTy (t : Ty) (m : String) : Option Ty :=
  match t with
  | .array e ro => arrayMethod e ro m
  | .tuple ts _ => arrayMethod (Ty.ofMembers ts) true m
  | .string | .lit (.str _) => stringMethod m
  | .object _ =>
    match t.field? m with
    | some (mode, f@(.fn ..)) => if mode.optional then none else some f
    | _ => none
  | _ => none

/-- The type of reading a property of a value of type `t` other than a method call. An array's
length is below 2^32; a string's length is unbounded, so its Number may round or be infinite. -/
def memberTy (t : Ty) (n : String) : Option Ty :=
  match t with
  | .array .. | .tuple .. => if n == "length" then some .nat else none
  | .string | .lit (.str _) => if n == "length" then some .number else none
  | _ => t.readField n

/-- The type of reading `o[k]`. Array elements may be absent unless a bounds fact says otherwise;
a tuple position needs a literal index. -/
def indexTy (t k : Ty) : Option Ty :=
  match t with
  | .array e _ => if sub k .number then some (Ty.join e .undefined) else none
  | .tuple ts _ =>
    match k with
    | .lit l => l.toNat?.bind fun i => ts[i]?
    | _ => none
  | .string | .lit (.str _) => if sub k .number then some (Ty.join .string .undefined) else none
  | _ => none

/-- Names of the properties of `Object.prototype`, which an optional property may not have: when
it is absent, reading it would find the prototype's. -/
def reservedNames : List String := (prototypeProperties.lookup "Object.prototype").getD []

/-- Whether an object literal with the given keys and value types may be stored with the object
type `fs`: every key is a property of `fs` accepting its value, and the other properties of
`fs` are optional ones that may be absent. -/
def storageOK (present : List (String × Ty)) (fs : List Field) : Bool :=
  (fs.map (·.1)).eraseDups.length == fs.length &&
  (present.map (·.1)).eraseDups.length == present.length &&
  present.all (fun (k, t) => match fs.lookup k with | some (_, ft) => sub t ft | none => false) &&
  fs.all fun (n, m, _) =>
    (present.lookup n).isSome || (m.optional && !reservedNames.contains n)

end JS.Types
