import Proof.Nbe.ValueTypeAgreement

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- An authorized native firing on a string-expansion exposure path preserves its application's full declared result type. The class, operation, authorization, numeral exposures and result are exactly the premises of `stepNative`; establishing the contract uses the validated operation and Nat/Bool signatures. It says nothing about a delta step at the same name. -/
def NativeStepsTyped (W : World) : Prop :=
  ∀ frame handle levels left right operation x y result expected,
    StringExposurePrefix W frame
      (.neutral (.const handle levels .Definition) [.app left, .app right]) →
    W.ClassIs handle .Definition → W.natOp handle = some operation → W.authorized handle →
    Derives W frame (.asNat left x) → Derives W frame (.asNat right y) →
    NativeResult W operation x y result →
    VTypeD W frame .full
      (.neutral (.const handle levels .Definition) [.app left, .app right]) expected →
    FullValueTypeAgreement W frame result expected


end Kernel.Proof.Nbe
