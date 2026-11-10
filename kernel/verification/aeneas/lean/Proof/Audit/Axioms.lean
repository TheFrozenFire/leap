import Lean.Util.CollectAxioms
import Proof.Audit.Modules

open Lean Elab Command

namespace Kernel.Proof.Audit

/-- The standard logical axioms and the exact boundary inventory in `Kernel/Model/Boundaries.md`. -/
def allowedAxioms : Array Name := #[
  `propext, `Classical.choice, `Quot.sound,
  `core.io.error.Error.Insts.CoreFmtDisplay.fmt,
  `core.mem.size_of,
  `std.env.var_os,
  `std.io.stdio._eprint,
  `std.sync.mpsc.SyncSender.send,
  `std.sync.mpsc.Receiver.try_recv,
  `alloc.io.read.Read.read.default,
  `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc,
  `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed,
  `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc,
  `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc,
  `parse.Input.finish,
  `ingest.lines,
  `ingest.linesT0read_innerclosure,
  `main,
  `parse.Input.submit,
  `std.thread.join_handle.JoinHandle,
  `std.sync.mpsc.Receiver,
  `std.sync.mpsc.SyncSender,
  `U32.Insts.CoreHashHash.hash,
  `U64.Insts.CoreHashHash.hash,
  `U128.Insts.CoreHashHash.hash,
  `Isize.Insts.CoreHashHash.hash,
  `Bool.Insts.CoreHashHash.hash,
  `Str.Insts.CoreHashHash.hash,
  `Slice.Insts.CoreHashHash.hash,
  `core.option.Option.Insts.CoreHashHash.hash,
  `num_bigint.biguint.BigUint.Insts.CoreHashHash.hash,
  `core.fmt.Formatter.debug_tuple_field2_finish,
  `core.fmt.Formatter.debug_tuple_field3_finish,
  `Str.Insts.CoreFmtDebug.fmt,
  `Str.Insts.CoreFmtDisplay.fmt,
  `Pair.Insts.CoreFmtDebug.fmt,
  `TupleWVUT.Insts.CoreFmtDebug.fmt,
  `Slice.Insts.CoreFmtDebug.fmt,
  `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
  `core.option.Option.Insts.CoreFmtDebug.fmt,
  `core.result.Result.Insts.CoreFmtDebug.fmt,
  `core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt,
  `alloc.fmt.format,
  `alloc.string.ToString.Blanket.to_string,
  `num_bigint.Model.padUnsignedDecimal,
  `num_bigint.Model.debugParseError,
  `Kernel.Model.mapCapacity,
  `Kernel.Model.mapCapacity_bound,
  `Kernel.Model.mapOrder,
  `Kernel.Model.mapOrder_perm,
  `Kernel.Model.setOrder,
  -- Rust HashSet traversal yields each member once, in an unspecified permutation.
  `Kernel.Model.setOrder_perm,
  `Kernel.Model.arcGetMut,
  `Kernel.Model.arcStrongCount,
  `Kernel.Model.vectorCapacity,
  `LibraryModel.effectfulSort,
  `Kernel.Shell.lines_spec,
  `Kernel.Shell.read_lines_spec,
  `Kernel.Shell.finish_spec,
  `Kernel.Shell.submit_spec]

/-- Audit every theorem and axiom from the imported proof packages, including private helpers. -/
elab "audit_proof_axioms" : command => do
  let env ← getEnv
  for axiomName in allowedAxioms do
    let some (.axiomInfo _) := env.find? axiomName
      | throwError "Axiom audit allowlist entry is not an axiom: {axiomName}"
  let mut checked : Nat := 0
  let mut used : NameSet := {}
  for entry in env.constants do
    let declName := entry.1
    let declInfo := entry.2
    let moduleName := match env.getModuleIdxFor? declName with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    unless (`Proof).isPrefixOf moduleName do continue
    let isProof := match declInfo with
      | .thmInfo _ | .axiomInfo _ => true
      | _ => false
    unless isProof do continue
    checked := checked + 1
    for axiomName in ← collectAxioms declName do
      unless allowedAxioms.contains axiomName do
        throwError "Axiom audit: {declName} depends on forbidden axiom {axiomName}"
      used := used.insert axiomName
  if checked == 0 then throwError "Axiom audit did not inspect any proof declarations"
  logInfo m!"Axiom audit: checked {checked} proof declarations; {used.size} allowed axioms used"

audit_proof_axioms

end Kernel.Proof.Audit
