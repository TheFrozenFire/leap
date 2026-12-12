module

public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.NestedKeyReplay
meta import LeapRefinement.Transfer.Derive

/-! Source equations for loops whose page reads retain an input base or a closure capture. -/

public section

set_option maxHeartbeats 600000 in
-- The name loop transports the fixed input name arena across each step.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.name_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.name_loop
  with "2.3.0"

set_option maxHeartbeats 600000 in
-- The wrapper instantiates name-loop agreement on the environment.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.name_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.name
  with "1.3.0"

set_option maxHeartbeats 600000 in
-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i1532174455_src
  from Leap.Host.Twin.Body.StdModel.any.i1532174455.LeapRefinement.Host.Twin.Bodies.L004_1
  with "1.0.1.0.0"

set_option maxHeartbeats 600000 in
-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i1755419342_src
  from Leap.Host.Twin.Body.StdModel.any.i1755419342.LeapRefinement.Host.Twin.Bodies.L004_2
  with "1.0.0.0"

set_option maxHeartbeats 600000 in
-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i3142245353_src
  from Leap.Host.Twin.Body.StdModel.any.i3142245353.LeapRefinement.Host.Twin.Bodies.L022_0
  with "1.0.0.0"

set_option maxHeartbeats 600000 in
-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.find.i3007632758_src
  from Leap.Host.Twin.Body.StdModel.find.i3007632758.LeapRefinement.Host.Twin.Bodies.L004_2
  with "1.0.0.0"

set_option maxHeartbeats 600000 in
-- The level loop combines level and name agreement at each step.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.level_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.level_loop
  with "2.1.0.0" "3.3.0"

set_option maxHeartbeats 600000 in
-- The wrapper instantiates level-loop agreement on the two stores.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.level_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.level
  with "1.1.0.0" "2.3.0"

set_option maxHeartbeats 600000 in
-- Agreement follows the annotation loop and the reads in its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.unannotated_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.unannotated_loop
  with "0.0.0.0" "0.0.1.0"

set_option maxHeartbeats 600000 in
-- Agreement follows levels and names in a constant-argument expression.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.constant_expr_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr_loop
  with "2.0.1.0.0" "2.1.3.0"

set_option maxHeartbeats 600000 in
-- The independence loop carries the input term arenas through its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.independent_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.independent_loop
  with "1.0.0.0" "1.0.1.0" "1.0.6.0"

set_option maxHeartbeats 600000 in
-- Agreement follows the job-ordering iteration over the fixed term arenas.
derive_transfer_source Leap.Host.Transfer.parse.reorder_jobs_loop1_loop0_src
  from Leap.Host.Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0
  with "4.0.0.0" "4.0.1.0"

set_option maxHeartbeats 600000 in
-- The innermost parameter check recovers the term and level reads.
derive_transfer_source Leap.Host.Transfer.parse.Input.params_within_fast_loop0_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0
  with "0.1.0.0" "40.0.0.0" "40.0.1.0" "40.0.2.0"

set_option maxHeartbeats 600000 in
-- The iterator transport preserves both stores for nested-key comparison.
derive_transfer_source Leap.Host.Transfer.StdModel.find.i205454776_src
  from Leap.Host.Twin.Body.StdModel.find.i205454776.LeapRefinement.Host.Twin.Bodies.L022_0
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.1.0.0"

set_option maxHeartbeats 600000 in
-- The traversal follows nested term and universe reads in each worklist step.
derive_transfer_source Leap.Host.Transfer.inductive.params_within_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.params_within_loop
  with "2.0.0.0" "2.0.1.0" "2.0.2.0" "2.1.0.0"

set_option maxHeartbeats 600000 in
-- The initial worklist specializes the loop agreement to this parameter slice.
derive_transfer_source Leap.Host.Transfer.inductive.params_within_src
  from Leap.Host.Twin.Body.Kernel.inductive.params_within
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.1.0.0"

set_option maxHeartbeats 600000 in
-- The predicate checks the rule body with its captured parameter slice.
derive_transfer_source Leap.Host.Transfer.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut_src
  from Leap.Host.Twin.Body.Kernel.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.1.0.0"

set_option maxHeartbeats 600000 in
-- The iterator repeats the captured rule predicate for each entry.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i2557791095_src
  from Leap.Host.Twin.Body.StdModel.any.i2557791095.LeapRefinement.Host.Twin.Bodies.L015_0
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.1.0.0"
