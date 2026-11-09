import Proof.Spec.BlockRecursorFamily
import Proof.Spec.BlockRuleReading

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- **The generated recursive calls are supported** at every fitting parameter frame: the graph's `supported` field for `recPred`. -/
theorem BlockReading.recPred_supported {r : BlockReading} (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V} :
    Sat V ((r.data (V := V)).params ψ).reverse ρp →
      BlockRecursorSupported (r.data (V := V)) ψ ρp (r.recPred ψ ρp) := by
  intro hs X hX c hc t ht j fs hfit u hu
  rw [BlockReading.data_params shape] at hs
  exact r.recursiveCall_supported shape positive holeGraded hs X hX c hc t ht j fs hfit u (mem_sep.mp hu).2

end Kernel.Proof.ModelConstruction
