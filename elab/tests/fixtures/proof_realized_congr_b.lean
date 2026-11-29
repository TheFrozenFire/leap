module
public import CompPoly.Data.Bytes.Bias
public meta import Lean.Meta.CongrTheorems
public section

/-! An importer reads the argument kinds of the congruence theorem its import's proof realized. -/

open Lean Meta in
run_meta logInfo m!"kinds: {(congrKindsExt.find? (← getEnv) `proofRealizedCongr.congr_simp).isSome}"
