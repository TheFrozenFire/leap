import Proof.Nbe.ManyBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Batched value application starts its footprint-preserving loop at zero. -/
theorem apply_many_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_many_footprint W names (Proof.Core.body fs) := by
  intro self f args out h G Δ a xs o hinv ha has hba hbas huo huf huas n hp hap hxp
  exact ih.apply_many_loop_footprint args self f 0#usize out h G Δ a xs o
    hinv ha has hba hbas huo huf huas n hp hap hxp

end Kernel.Proof.Nbe
