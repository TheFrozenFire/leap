import Layered.Check.NdjsonRecords
import Layered.Check.AddTyped
import Layered.Check.CheckBlock
import Layered.Check.Unwind

/-!
# NDJSON Inductive Records (`inductive.rs:474-482`, `639-720`, `837-880`)

`inductive::add` reads a block's types, constructors and recursors with `base_decl`, computes the block
header, orders the constructors and checks the block with the supplied recursors. The reading keeps the
input, and every declaration it builds names a constant and has a closed type when the index maps hold
live handles (`IngestTablesOK`) and the views map name handles to name handles (`VisibleOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-! ### Reading the records -/

theorem err_ne_ok {α β : Type} {e : β} {x : α} : (core.result.Result.Err e : core.result.Result α β) ≠ .Ok x :=
  fun h => by cases h



deriving instance DecidableEq for parse.Constant




end Layered.Check
