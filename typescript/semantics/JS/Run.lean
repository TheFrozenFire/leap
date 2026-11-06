import JS.Realm

/-!
# Running modules

Evaluating a module and calling one of its exports, and a serialization of the result that a
JavaScript engine can produce too, for differential testing.
-/

namespace JS

open JSString (ofString)

/-- The outcome of running a program: a value, a thrown exception, or no result. -/
inductive Outcome where
  | value (v : Value)
  | exception (v : Value)
  | outOfFuel
  | unsupported (what : String)

/-- Evaluates a module body without calling an export. Normal completion returns undefined. -/
def runModule (fuel : Nat) (m : Module) : Outcome × State :=
  match ((evalModule fuel m).run initialState).run with
  | (.ok _, s) => (.value .undefined, s)
  | (.error (.throw v), s) => (.exception v, s)
  | (.error .outOfFuel, s) => (.outOfFuel, s)
  | (.error (.unsupported what), s) => (.unsupported what, s)

/-- Evaluates the module and calls its export `entry` with the arguments. -/
def runExport (fuel : Nat) (m : Module) (entry : String) (args : List Value) : Outcome × State :=
  let prog : M Value := do
    let menv ← evalModule fuel m
    let some (_, localName) := m.exports.find? (·.1 = entry) | unsupported s!"no export {entry}"
    let f ← getBinding menv localName
    callFunction fuel f .undefined args
  match (prog.run initialState).run with
  | (.ok v, s) => (.value v, s)
  | (.error (.throw v), s) => (.exception v, s)
  | (.error .outOfFuel, s) => (.outOfFuel, s)
  | (.error (.unsupported what), s) => (.unsupported what, s)

def hexDigits (n : Nat) (width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- The serialization of a string: its code units in hexadecimal, so that lone surrogates are
exact. -/
def serializeString (s : JSString) : String :=
  "\"" ++ String.join (s.units.map fun c => hexDigits c.toNat 4) ++ "\""

/-- A serialization of a value that a JavaScript engine can compute too:
`u` undefined, `null`, `true`, `false`, `n:` and the 16 hexadecimal digits of a Number's bits
(NaN as `n:nan`), strings as their code units in hexadecimal, symbols as `symbol:` and the
serialization of their description, arrays as `[e,…]` with holes
empty, functions as `function`, error objects as `error:` and the serialization of their
`name` (messages of the errors the engine throws are implementation-defined), other objects as
`{key:value,…}` over their own enumerable String-keyed properties in [[OwnPropertyKeys]] order, an accessor
property's value as `accessor`. Nesting deeper than `depth` is `…`. -/
partial def serialize (s : State) (depth : Nat) (v : Value) : String :=
  match v with
  | .undefined => "u"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .number n => if n.isNaN then "n:nan" else "n:" ++ hexDigits n.bits.toNat 16
  | .string str => serializeString str
  | .symbol sym =>
    "symbol:" ++ match s.symbols[sym]? with
      | some (some d) => serializeString d
      | _ => "u"
  | .object l =>
    if depth = 0 then "…" else
    match s.obj? l with
    | none => "dangling"
    | some o =>
      match o.kind with
      | .array length _ =>
        let elems := (List.range length).map fun i => match o.ownProperty? (.ofNat i) with
          | none => ""
          | some (.data v ..) => serialize s (depth - 1) v
          | some (.accessor ..) => "accessor"
        "[" ++ ",".intercalate elems ++ "]"
      | .closure _ | .builtin _ => "function"
      | .error =>
        "error:" ++ (match ((findProperty? l (ofString "name")).run.run s).1 with
          | .ok (some (.data v ..)) => serialize s (depth - 1) v
          | .ok (some (.accessor ..)) => "accessor"
          | _ => "u")
      | _ =>
        let keys := ((enumerationKeys l).run.run s).1
        match keys with
        | .ok keys =>
          let keys := stringKeys keys
          let fields := keys.filterMap fun k => match o.ownProperty? (.string k) with
            | some (.data v _ true _) => some (serializeString k ++ ":" ++ serialize s (depth - 1) v)
            | some (.accessor _ _ true _) => some (serializeString k ++ ":accessor")
            | _ => none
          "{" ++ ",".intercalate fields ++ "}"
        | .error _ => "dangling"

def Outcome.serialize (s : State) : Outcome → String
  | .value v => JS.serialize s 8 v
  | .exception v => "throw:" ++ JS.serialize s 8 v
  | .outOfFuel => "out-of-fuel"
  | .unsupported what => "unsupported:" ++ what

end JS
