import JS.Json
import JS.Run

open JS

def main (args : List String) : IO UInt32 := do
  try
    let [file, entry, fuel] := args | throw (IO.userError "usage: jsrun AST.json EXPORT FUEL")
    let some fuel := fuel.toNat? | throw (IO.userError "fuel must be a natural number")
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let ast ← IO.ofExcept (Module.ofJson json)
    let (outcome, state) := runExport fuel ast entry []
    IO.println (outcome.serialize state)
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
