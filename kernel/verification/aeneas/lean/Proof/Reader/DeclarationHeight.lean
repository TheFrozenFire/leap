import Proof.Reader.DeclarationSource

open Aeneas Aeneas.Std Result WP
namespace Kernel.Proof.Reader
noncomputable section

/-- A successful checked conversion retains the natural height of a regular definition hint. -/
theorem declaration_height_value {n : U64} {height : U32}
    {result : core.result.Result U32 core.num.error.TryFromIntError}
    (hc : U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from n = ok result)
    (ho : core.result.Result.ok result = ok (some height)) : height.val = n.val := by
  cases result with
  | Err error => simp [core.result.Result.ok] at ho
  | Ok value =>
    have hv : value = height := by simpa [core.result.Result.ok] using Result.ok_injective ho
    subst value
    simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar] at hc
    split at hc
    · rename_i hb
      have hv := UScalar.cast_inBounds_spec .U32 n hb
      simp only [lift, spec_ok] at hv
      simp only [lift, bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hc
      rw [←hc]
      exact hv
    · simp at hc

end
end Kernel.Proof.Reader
