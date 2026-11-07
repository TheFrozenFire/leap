import JS.Types.Check
import JS.Types.Json

open JS JS.Types

/-- `jstypecheck TYPED.json`: type checks a typed module from `ts2ast.ts --typed`. Prints each
export with its type, or the type error as `file:line:column: message` with exit status 1. -/
def main (args : List String) : IO UInt32 := do
  try
    let [file] := args | throw (IO.userError "usage: jstypecheck TYPED.json")
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let tm ← IO.ofExcept (TypedModule.ofJson json)
    match typecheck tm with
    | .ok sig =>
      for (name, t) in sig do IO.println s!"{name}: {t}"
      return 0
    | .error e =>
      IO.println (tm.format e)
      return 1
  catch e =>
    IO.eprintln e.toString
    return 2
