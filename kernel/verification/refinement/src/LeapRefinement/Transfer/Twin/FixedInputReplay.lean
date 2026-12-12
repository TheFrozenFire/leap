module

public import LeapRefinement.Transfer.ClosureFrames
public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Source equations whose loop invariants retain the input storage bases. -/

public section

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.free_at_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_at
  with "0.0.0" "0.6.0"

derive_transfer_source Leap.Host.Transfer.verified_structural.head_arity_loop_src
  from Leap.Host.Twin.Body.Kernel.verified_structural.head_arity_loop
  with "1.0.0" "1.1.0"

derive_transfer_source Leap.Host.Transfer.verified_structural.spine_loop_src
  from Leap.Host.Twin.Body.Kernel.verified_structural.spine_loop
  with "1.0.0" "1.1.0"

derive_transfer_source Leap.Host.Transfer.check.Checker.annotation_src
  from Leap.Host.Twin.Body.Kernel.check.Checker.annotation
  with "0.0.0.0.0.0" "0.0.0.0.1.0"

derive_transfer_source Leap.Host.Transfer.check.Checker.consecutive_loop_src
  from Leap.Host.Twin.Body.Kernel.check.Checker.consecutive_loop
  with "2.0.0.0" "2.0.1.0"

derive_transfer_source Leap.Host.Transfer.error.Diagnostic.attach_loop1_src
  from Leap.Host.Twin.Body.Kernel.error.Diagnostic.attach_loop1
  with "10.0.0.0" "10.0.1.0" "10.0.2.0" "10.0.4.0" "10.0.5.0"

derive_transfer_source Leap.Host.Transfer.inductive.constructor_field_origins_src
  from Leap.Host.Twin.Body.Kernel.inductive.constructor_field_origins
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.verified_structural.head_arity_src
  from Leap.Host.Twin.Body.Kernel.verified_structural.head_arity
  with "0.0.0" "0.1.0"

derive_transfer_source Leap.Host.Transfer.verified_structural.spine_src
  from Leap.Host.Twin.Body.Kernel.verified_structural.spine
  with "0.0.0" "0.1.0"

derive_transfer_source Leap.Host.Transfer.check.Checker.consecutive_src
  from Leap.Host.Twin.Body.Kernel.check.Checker.consecutive
  with "0.0.0.0.0.0" "0.0.0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.generation_error_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.generation_error_loop0
  with "1.0.0.0.0" "1.0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.signature_binder_origins_src
  from Leap.Host.Twin.Body.Kernel.inductive.signature_binder_origins
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.try_meta_at_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.try_meta_at
  with "0.0.0" "0.3.0" "0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure
  with "0.0.0.0" "0.0.2.0" "2.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1
  with "0.0.0.0" "0.0.2.0" "2.0.0"

derive_transfer_source Leap.Host.Transfer.term.Terms.head_arity_src
  from Leap.Host.Twin.Body.Kernel.term.Terms.head_arity
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.term.Terms.spine_src
  from Leap.Host.Twin.Body.Kernel.term.Terms.spine
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_field_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_field
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_ctor_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_ctor_loop
  with "3.0.0.0" "3.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_ctor_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_ctor
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_family_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_family_loop0_loop0
  with "3.0.0.0" "3.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_family_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_family_loop0
  with "3.0.0.0" "3.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.zero_rank_scan_family_src
  from Leap.Host.Twin.Body.Kernel.inductive.zero_rank_scan_family
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once_src
  from Leap.Host.Twin.Body.Kernel.inductive.params_within.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
  with "0.0.1.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.with_const_universe_args_from_packed.i3651017524_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed.i3651017524.LeapRefinement.Host.Twin.Bodies.L005_1
  with "0.2.0" "2.0.1.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.with_const_universe_args.i1914011973_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args.i1914011973.LeapRefinement.Host.Twin.Bodies.L005_1
  with "0.0.0" "0.2.0" "2.0.1.0.0"

derive_transfer_source Leap.Host.Transfer.inductive.dependencies.DependencyWalk.expressions_resolving_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.dependencies.DependencyWalk.expressions_resolving_loop
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.5.0"

derive_transfer_source Leap.Host.Transfer.inductive.dependencies.DependencyWalk.expressions_resolving_src
  from Leap.Host.Twin.Body.Kernel.inductive.dependencies.DependencyWalk.expressions_resolving
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.5.0"

derive_transfer_source Leap.Host.Transfer.parse.views.ModuleViews.canonical_ranks_src
  from Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks
  with "0.2" "0.3" "0.4"

set_option maxHeartbeats 1800000 in
-- Schema matching replays the nested scans of the fixed declaration array.
derive_transfer_source Leap.Host.Transfer.nbe.string_schema.matches_schema_flat_src
  from Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.1.0.0"
