import Proof.Nbe.InferApplicationFootprintBT
import Proof.Nbe.InferProjectionFootprintBT
import Proof.Nbe.InferPiFootprintBT
import Proof.Nbe.InferLetFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Compound inference retains its source prefix in each syntax-directed branch. -/
theorem infer_compound_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (loop : InferLoopFootprintContract W names (Proof.Core.infer_compound_loop fs))
    (projection : ProjectionTypeFootprintContract W names (Proof.Core.projection_type fs))
    (lamBinder : InferBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs
        (env, body) (self, a)))
    (piBinder : ∀ check, InferLevelBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs
        (env, check, body) (self, a))) :
    InferFootprintContract W names (Proof.Core.infer_compound (Proof.Core.body fs)) := by
  intro check self env e out call G Δ σ inv read below usable terms n prefixes term within
  dsimp only [Proof.Core.infer_compound, Proof.Core.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨node, readNode, call⟩ := bind_eq_ok call
  have worldNode := inv.world.terms view e node viewed readNode
  cases node with
  | App f a => exact inferApp_footprint ih infer loop call inv viewed read below usable terms prefixes term within
  | Lam dom body => exact inferLam_footprint ih infer sort lamBinder call inv worldNode read below usable terms prefixes term within
  | Pi dom body => exact inferPi_footprint ih infer sort piBinder call inv worldNode read below usable terms prefixes term within
  | Let ty value body => exact inferLet_footprint ih infer sort conv call inv worldNode read below usable terms prefixes term within
  | Proj decl field s => exact inferProj_footprint ih infer projection call inv worldNode read below usable terms prefixes term within
  | Bound i | Free i | «Sort» l | Const nm levels | Nat value | Str value => simp at call

/-- Guarded inference delegates its prefix bound to compound inference at the same checking grade. -/
theorem infer_closure_footprint_body {W names fs}
    (compound : InferFootprintContract W names (Proof.Core.infer_compound fs)) :
    InferFootprintContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs) (check, env, e) self) := compound

end Kernel.Proof.Nbe
