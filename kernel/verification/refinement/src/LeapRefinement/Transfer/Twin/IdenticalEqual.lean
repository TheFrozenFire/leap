module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.ScopeBackendM4
public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Source transfers for the structural equality used by the identical-declaration check. -/

public section

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level_loop
  with "2.1.0.0"

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level
  with "1.1.0.0"

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0
  with "1.1.0.0"

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_loop0_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0
  with "2.0.0.0" "2.0.1.0" "2.0.2.0" "2.0.4.0" "2.0.5.0" "2.1.0.0"

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.1.0.0"

set_option maxHeartbeats 600000 in
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.signature_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.signature
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.1.0.0"
