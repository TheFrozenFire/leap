import Kernel.Funs
import Proof.MutualFixpoint

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-! Read-back is a simultaneous fixed point of its own over the evaluator, which never calls it. -/
fixpoint_block Proof.Quote for Kernel.nbe.Engine.quote
