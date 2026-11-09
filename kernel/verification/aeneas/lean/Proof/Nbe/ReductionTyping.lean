import Proof.Nbe.RecursorRulesTyped
import Proof.Nbe.NativeStepsTyped
import Proof.Nbe.QuotSignatures
import Proof.Nbe.ReductionReads

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Every supplied continuation of a literal's weak-head reduction stays on its exposure path. -/
theorem StringExposurePrefix.whnf {W frame source result}
    (exposure : StringExposurePrefix W frame source) (reduced : WhnfD W frame source result) :
    StringExposurePrefix W frame result := by
  obtain ⟨literal, expansion, expanded, path⟩ := exposure
  exact ⟨literal, expansion, expanded, path.trans reduced⟩

/-- The executable primitive reductions whose typing comes from the declaration package. The native case retains its actual arithmetic witnesses, so a delta step at the same definition is not treated as a native firing. -/
inductive PrimitiveStep (W : World) (frame : Ctx) : CVal → CVal → Prop
  | recursor {handle levels eliminations result} :
      Derives W frame (.step (.neutral (.const handle levels .Recursor) eliminations) result) →
      PrimitiveStep W frame (.neutral (.const handle levels .Recursor) eliminations) result
  | native {handle levels left right operation x y result} :
      W.ClassIs handle .Definition → W.natOp handle = some operation → W.authorized handle →
      Derives W frame (.asNat left x) → Derives W frame (.asNat right y) →
      NativeResult W operation x y result →
      PrimitiveStep W frame
        (.neutral (.const handle levels .Definition) [.app left, .app right]) result
  | quotient {handle levels tag eliminations result} :
      (tag = .QuotLift ∨ tag = .QuotInd) →
      Derives W frame (.step (.neutral (.const handle levels tag) eliminations) result) →
      PrimitiveStep W frame (.neutral (.const handle levels tag) eliminations) result

/-- Primitive-step evidence retains the actual reduction derivation. -/
theorem PrimitiveStep.derives {W frame source result}
    (step : PrimitiveStep W frame source result) : Derives W frame (.step source result) := by
  cases step with
  | recursor reduction => exact reduction
  | native tag operation authorized left right result =>
    exact .stepNative tag operation authorized left right result
  | quotient _ reduction => exact reduction

/-- The three declaration contracts discharge their exact executable reduction cases in full value-type preservation. -/
theorem PrimitiveStep.typed {W frame source result expected}
    (step : PrimitiveStep W frame source result)
    (recursors : RecursorRulesTyped W) (native : NativeStepsTyped W) (quotient : QuotSignatures W)
    (exposure : StringExposurePrefix W frame source)
    (typed : VTypeD W frame .full source expected) :
    FullValueTypeAgreement W frame result expected := by
  cases step with
  | recursor reduction => exact recursors _ _ _ _ _ _ exposure reduction typed
  | native tag operation authorized left right result =>
    exact native _ _ _ _ _ _ _ _ _ _ exposure tag operation authorized left right result typed
  | quotient tag reduction => exact quotient.steps _ _ _ _ _ _ _ exposure tag reduction typed

end Kernel.Proof.Nbe
