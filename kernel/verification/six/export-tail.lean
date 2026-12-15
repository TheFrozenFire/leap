
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let f ← IO.FS.Handle.mk ".lake/build/six.jsonl" .write
  ReleaseAudit.writeContracts env (ReleaseAudit.claimRoots.getState env) f

#print axioms Layered.Check.nested_transaction_trace
#print axioms Layered.Check.footprint_relative_soundness_and_consistency
#print axioms Layered.Check.kernel_consistent
#print axioms Leap.EndStatement.kernel_sound_of_obligations
#print axioms Leap.EndStatement.positional_sound_of_obligations

open Lean Elab Command in
run_cmd do
  let f ← IO.FS.Handle.mk ".lake/build/six-axioms.tsv" .write
  for n in ReleaseAudit.claimRoots.getState (← getEnv) do
    let axs ← liftCoreM (Lean.collectAxioms n)
    for ax in axs.qsort Name.lt do
      f.putStrLn (toString n ++ "\t" ++ toString ax)
  f.flush
