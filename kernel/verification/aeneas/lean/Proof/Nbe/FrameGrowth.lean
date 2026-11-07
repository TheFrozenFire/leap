import Proof.Nbe.Contracts

namespace Kernel.Proof.Nbe

/-- Origins are usable in a grown frame with the same context. -/
theorem FrameGrows.allows {Δ Δ' : Ctx} (h : FrameGrows Δ Δ') {o : LocalOrigin}
    (ho : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact h.context.trans ho

end Kernel.Proof.Nbe
