/- Reads public export forms from fixture modules compiled separately by stock Lean 4.35.
   The complete output is stock-forms.jsonl, including auxiliary declarations; the native fixture checks all public names/forms and original-proof provenance, and does not claim complete interface compatibility. -/
import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in args do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for c in data.constants do
      let form := match c with
        | .axiomInfo _ => "axiom"
        | _ => "as-is"
      IO.println <| Json.compress <| Json.mkObj [("module", mod), ("name", c.name.toString), ("form", form)]
