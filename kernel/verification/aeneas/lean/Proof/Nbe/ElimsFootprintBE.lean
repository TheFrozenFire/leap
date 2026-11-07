import Proof.Nbe.ElimsBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Elimination application starts its footprint-preserving loop with an empty argument buffer. -/
theorem apply_elims_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_elims_footprint W names (Proof.Core.body fs) := by
  intro self f elims out h G Δ a es o hinv ha hes hba hbes huo huf hues n hp hap hep
  dsimp only [Proof.Core.apply_elims, Proof.Core.body] at h
  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
  cases Result.ok_injective hargs
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact ih.apply_elims_loop_footprint _ self f _ out h G Δ a [] es o hinv ha .nil
    (by simpa using hes) hba (by simp) hbes huo huf (by simp) (by simpa using hues)
    n hp hap (by simp) hep

end Kernel.Proof.Nbe
