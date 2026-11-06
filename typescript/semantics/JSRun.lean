import JS.Json
import JS.Run

open JS

/-- The thrown object's constructor name, for runtime-negative conformance tests; getters on the
way run with the given fuel. -/
def exceptionType (fuel : Nat) (state : State) (v : Value) : Option String :=
  let call := callFunction fuel
  let readType : M Value := do
    let .object l := v | pure .undefined
    getV call (← getProp call l (JSString.ofString "constructor")) (JSString.ofString "name")
  match (readType.run state).run with
  | (.ok (.string name), _) => some name.toString
  | _ => none

/-- Structured module completion reporting, including user-defined error constructors. -/
def moduleOutcome (fuel : Nat) (state : State) : Outcome → Lean.Json
  | .value _ => Lean.Json.mkObj [("status", .str "completed")]
  | .exception v => Lean.Json.mkObj [
      ("status", .str "threw"), ("value", .str (JS.serialize state 8 v)),
      ("errorType", (exceptionType fuel state v).elim .null Lean.Json.str)]
  | .outOfFuel => Lean.Json.mkObj [("status", .str "out-of-fuel")]
  | .unsupported what => Lean.Json.mkObj [("status", .str "unsupported"), ("reason", .str what)]

def main (args : List String) : IO UInt32 := do
  try
    let [file, entry, fuel] := args | throw (IO.userError "usage: jsrun AST.json EXPORT|--module FUEL")
    let some fuel := fuel.toNat? | throw (IO.userError "fuel must be a natural number")
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let ast ← IO.ofExcept (Module.ofJson json)
    let (outcome, state) := if entry == "--module" then runModule fuel ast else runExport fuel ast entry []
    IO.println (if entry == "--module" then (moduleOutcome fuel state outcome).compress else outcome.serialize state)
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
