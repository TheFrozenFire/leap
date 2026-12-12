module

public import LeapRefinement.Transfer.Twin.ProjectionReplay
meta import LeapRefinement.Transfer.Derive

/-! Source equations for nested-key comparison and the reads that it shares. -/

public section

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.view_node_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node
  with "0.0.0" "0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.const_universe_args_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args
  with "0.0.0" "0.2.0"

set_option maxHeartbeats 600000 in
-- Agreement follows the nested-key constructor dispatch.
derive_transfer_source Leap.Host.Transfer.nested_key.same_key_src
  from Leap.Host.Twin.Body.Kernel.nested_key.same_key
  with "0.0.0" "0.1.0" "0.2.0" "0.4.0" "0.5.0" "1.0"

set_option maxHeartbeats 600000 in
-- The term wrapper instantiates agreement on its storage and levels.
derive_transfer_source Leap.Host.Transfer.term.Terms.same_nested_key_src
  from Leap.Host.Twin.Body.Kernel.term.Terms.same_nested_key
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.0.4.0" "0.0.5.0" "0.1.0.0"

set_option maxHeartbeats 600000 in
-- Agreement checks the inner prefix loop and its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix_loop0_loop0
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.1.0.0"

set_option maxHeartbeats 600000 in
-- Agreement follows comparison through the captured term store.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.0.4.0" "0.0.0.5.0" "0.0.1.0.0"

set_option maxHeartbeats 600000 in
-- The lookup loop instantiates agreement at every key comparison.
derive_transfer_source Leap.Host.Transfer.inductive.find_nested_key_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.find_nested_key_loop
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.1.0.0"

set_option maxHeartbeats 600000 in
-- Agreement composes the inner prefix loop with the outer iteration.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix_loop0
  with "3.0.0.0" "3.0.1.0" "3.0.2.0" "3.0.4.0" "3.0.5.0" "3.1.0.0"

set_option maxHeartbeats 600000 in
-- The lookup wrapper instantiates the loop agreement.
derive_transfer_source Leap.Host.Transfer.inductive.find_nested_key_src
  from Leap.Host.Twin.Body.Kernel.inductive.find_nested_key
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.1.0.0"

set_option maxHeartbeats 600000 in
-- The prefix wrapper instantiates the outer loop agreement.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.0.4.0" "0.0.5.0" "0.1.0.0"
