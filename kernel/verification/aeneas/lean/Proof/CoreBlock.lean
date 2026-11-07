import Kernel.Funs
import Proof.MutualFixpoint

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-! The evaluator, conversion and inference share this simultaneous fixed point. -/
fixpoint_block Proof.Core for Kernel.nbe.Engine.under01Boolcongruent_stepclosure
