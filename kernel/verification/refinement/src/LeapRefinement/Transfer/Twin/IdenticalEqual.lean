module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.ScopeBackendM4
public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Source transfers for the structural equality used by the identical-declaration check. -/

public section

set_option maxHeartbeats 600000 in
-- The loop proof follows the returned state through both universe reads and their nested dispatch.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level_loop
  with "2.1.0.0"

set_option maxHeartbeats 600000 in
-- The wrapper checks agreement on the initialized comparison worklist.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level
  with "1.1.0.0"

set_option maxHeartbeats 600000 in
-- Each pooled argument may dispatch into a universe comparison.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0
  with "1.1.0.0"

set_option maxHeartbeats 600000 in
-- Each node comparison dispatches through the term kind and the pending worklist.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_loop0_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0
  with "2.0.0.0" "2.0.1.0" "2.0.2.0" "2.0.4.0" "2.0.5.0" "2.1.0.0"

set_option maxHeartbeats 600000 in
-- The wrapper instantiates agreement on its whole initialized expression worklist.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.1.0.0"

set_option maxHeartbeats 600000 in
-- Agreement follows the name and parameter checks before the expression loop.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.signature_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.signature
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.1.0.0"
