module

public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Shared reply-agreement source equations for storage reads and packed-node views. -/

public section

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.unpack_levels_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed
  with "0.1.0" "0.2.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.free_bound_lookup_base_loop_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop
  with "0.6.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.free_bound_lookup_base_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base
  with "0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.free_slow_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow
  with "0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.PackedNode.decode_view.i3403169984_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3403169984.LeapRefinement.Host.Twin.Bodies.L003_7
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.view_node_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node
  with "0.0.0" "0.1.0"
