import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.Synthetic

/-! Packed table reads for declaration names and copy screening. -/

-- Register the two map specializations and the arena index before deriving the loop.
derive_transfer_source Layered.Stateful.DeclareTransfer.decls_contains_key_L000_7_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_7
  with "0"

derive_transfer_source Layered.Stateful.DeclareTransfer.names_index_L000_5_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_5
  with "0.0"

derive_transfer_source Layered.Stateful.DeclareTransfer.contains_copy_route_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_7
  with "0"

derive_transfer_source Layered.Stateful.DeclareTransfer.screen_copy_name_src
  from Leap.Host.Twin.Body.Kernel.parse.views.Input.screen_copy_name
  with "0.1.1.0" "0.1.3.0" "0.31.15" "0.31.19"

derive_transfer_source Layered.Stateful.DeclareTransfer.screen_copy_names_src
  from Leap.Host.Twin.Body.Kernel.parse.views.Input.screen_copy_names
  with "0.1.1.0" "0.1.3.0" "0.31.15" "0.31.19"
