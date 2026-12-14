module

public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Shared reply-agreement source equations for node storage reads and decoding. -/

public section

derive_transfer_source Leap.Host.Transfer.scope_backend.PackedNode.decode_view.i3403169984_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3403169984.LeapRefinement.Host.Twin.Bodies.L003_7
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.view_node_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node
  with "0.0.0" "0.1.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_packed_L000_9_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_nats_L000_9_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2805640494.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_strs_L000_10_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1803398216.LeapRefinement.Host.Twin.Bodies.L000_10
  with "0.0"
