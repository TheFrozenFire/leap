import Proof.Nbe.SemanticFresh
import Proof.Nbe.SizedRename

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Re-choosing a recorded fresh rigid

The shift argument, on sized derivations (`DerivesS.rename`): in a frame whose
local types mention no rigid variable, moving a binder's level `k` up to `k'`
renames a derivation in the same frame with the same size (`DerivesS.shift`)
and fixes every code below `k`. A recorded codomain comparison at `k` then
holds at every higher level (`codomain_refresh`), as a certificate's body
check does (`DerivesS.alpha`). -/

/-- **The shift argument**: in a frame whose local types mention no rigid
variable, moving level `k` up to `k'` renames a derivation in the same frame,
with the same size. -/
theorem DerivesS.shift {W Δ f s} (h : DerivesS W Δ f s) (hloc : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (k k' : Nat) : DerivesS W Δ (f.rename (shiftUp k k')) s := by
  have hΔ : Δ.rename (shiftUp k k') = Δ :=
    Ctx.rename_eq_self fun j _ i l hil => (hloc i l hil).fresh (Nat.zero_le j)
  simpa only [hΔ] using h.rename (shiftUp_strictMono (k := k) (k' := k'))

/-- **A recorded codomain comparison at a higher rigid.** The two
instantiations at `k : dx` of Π-like codes below `k`, and their comparison,
hold at every `k' ≥ k` for the shifted results, with the same sizes. -/
theorem codomain_refresh {W Δ} (hloc : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {x y dx k k' bx by' s₄ s₅ s₆} (hk : k ≤ k') (hx : x.Below k) (hy : y.Below k) (hdx : dx.Below k)
    (h₄ : DerivesS W Δ (.inst x (.rigidVar k dx) bx) s₄) (h₅ : DerivesS W Δ (.inst y (.rigidVar k dx) by') s₅)
    (h₆ : DerivesS W Δ (.conv bx by') s₆) :
    DerivesS W Δ (.inst x (.rigidVar k' dx) (bx.rename (shiftUp k k'))) s₄ ∧
      DerivesS W Δ (.inst y (.rigidVar k' dx) (by'.rename (shiftUp k k'))) s₅ ∧
      DerivesS W Δ (.conv (bx.rename (shiftUp k k')) (by'.rename (shiftUp k k'))) s₆ := by
  have r₄ := h₄.shift hloc k k'
  have r₅ := h₅.shift hloc k k'
  have r₆ := h₆.shift hloc k k'
  simp only [Form.rename, CVal.rename_rigidVar, shiftUp_self hk, CVal.shift_eq_self hx,
    CVal.shift_eq_self hy, CVal.shift_eq_self hdx] at r₄ r₅ r₆
  exact ⟨r₄, r₅, r₆⟩

end Kernel.Proof.Nbe
