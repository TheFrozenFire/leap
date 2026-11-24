/-
StockKernel.lean: stock Lean's kernel on one module of a built project, as leanchecker checks a module.

  lean --load-dynlib=libinstructions.so --run StockKernel.lean MODULE OUT

Imports the module's imports from their .olean files, collects the constants the module itself adds (from its most
private .olean part, which subsumes the others), and replays exactly those into the imported environment with
`Kernel.Environment.replay`, Lean's kernel checking each. Writes OUT, one JSON object: the module, whether the kernel
accepted every constant, the number of constants, and the user instructions the calling thread retired during the
replay alone (not the import or the .olean reads).
-/
import Lean.Replay

open Lean

@[extern "l_Leap_instructions"] opaque Leap.instructions : BaseIO Nat

unsafe def main (args : List String) : IO UInt32 := do
  let [module, out] := args | throw <| IO.userError "usage: StockKernel.lean MODULE OUT"
  initSearchPath (← findSysroot)
  let module := module.toName
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (mod, _) := parts[0]? | throw <| IO.userError s!"no module data for {module}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"no module data for {module}"
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in last.constNames, ci in last.constants do
    newConstants := newConstants.insert name ci
  let kernel := env.toKernelEnv
  let i₀ ← Leap.instructions
  let ok ← try
    discard <| kernel.replay newConstants
    pure true
  catch _ => pure false
  let i₁ ← Leap.instructions
  IO.FS.writeFile out <| (Json.mkObj [("module", toJson module.toString), ("ok", toJson ok),
    ("constants", toJson newConstants.size), ("instructions", toJson (i₁ - i₀))]).compress ++ "\n"
  return 0
