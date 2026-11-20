/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
import LeapExport.Basic

open Lean LeapExport

/-- Identity of the per-module writer, including the metadata it chooses to keep. -/
private def moduleFormat : String := Id.run do
  let basic : String := include_str "LeapExport/Basic.lean"
  let binary : String := include_str "LeapExport/Binary.lean"
  let mix (h : UInt64) (b : UInt8) := (h ^^^ b.toUInt64) * 0x100000001b3
  let h := basic.toUTF8.foldl mix 0xcbf29ce484222325
  return s!"fnv64-{binary.toUTF8.foldl mix (mix h 0)}\n"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (opts, args) := args.partition (fun s => s.startsWith "--" && s.length ≥ 3)
  let (imports, constants) := args.span (· != "--")
  let imports := imports.toArray.map fun mod => { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let names? := constants.tail?.map fun cs =>
    cs.map fun c => Syntax.decodeNameLit ("`" ++ c) |>.get!
  if let some dir := opts.findSome? (·.dropPrefix? "--modules=" |>.map (·.toString)) then
    let dir : System.FilePath := dir
    let marker := dir / "export-format"
    if ← marker.pathExists then IO.FS.removeFile marker
    dumpModules env dir names? opts
    if names?.isNone then IO.FS.writeFile marker moduleFormat
    return
  dumpEnv env names? opts
