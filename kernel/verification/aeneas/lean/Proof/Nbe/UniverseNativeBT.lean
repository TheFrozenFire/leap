import Proof.Nbe.UniverseSyntaxBT
import Proof.Nbe.Provenance

namespace Kernel.Proof.Nbe

/-- The native reduction-world invariant supplies the string constructor's class. -/
theorem ReductionWF.stringConstructorClass {W} (h : ReductionWF W) : StringConstructorClass W :=
  h.stringCtor

/-- The native reduction-world invariant supplies monomorphic inference replay. -/
theorem scopeIndependentInfer_of_reductionWF {W names} (h : ReductionWF W) :
    ScopeIndependentInferBT W names :=
  scopeIndependentInfer_of_stringConstructorBT h.stringConstructorClass

end Kernel.Proof.Nbe
