import Proof.Nbe.ValueTypeAgreement

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Each actual iota step on a string-expansion exposure path preserves the full type of its recursor application, up to the recorded comparison. The step includes the selected installed rule, its universe instance, the actual parameter/minor/field applications and remaining eliminations. Its certificate must justify the RHS against the declared result in the current world; supplied and restored rules retain their original checking source and `RuleLink`, without assuming that declaration replacement is a world extension. -/
def RecursorRulesTyped (W : World) : Prop :=
  ∀ frame handle levels eliminations result expected,
    StringExposurePrefix W frame (.neutral (.const handle levels .Recursor) eliminations) →
    Derives W frame (.step (.neutral (.const handle levels .Recursor) eliminations) result) →
    VTypeD W frame .full (.neutral (.const handle levels .Recursor) eliminations) expected →
    FullValueTypeAgreement W frame result expected


end Kernel.Proof.Nbe
