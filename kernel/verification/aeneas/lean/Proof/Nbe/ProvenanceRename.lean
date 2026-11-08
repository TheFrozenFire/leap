import Proof.Nbe.SemanticFresh
import Proof.Nbe.SizedRename

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Re-choosing a recorded fresh rigid

The swap argument, on sized derivations (`DerivesS.rename`): in a frame whose
local types mention no rigid variable, swapping two levels renames a
derivation in the same frame with the same size (`DerivesS.swap`) and fixes
every code fresh for both levels. With a level fresh for every code in scope
(`exists_fresh`), a recorded codomain comparison holds at it
(`codomain_refresh`), as a certificate's body check does (`DerivesS.alpha`). -/

/-- The swap of two levels fixes a code fresh for both. -/
theorem CVal.swap_eq_self {k k' : Nat} {a : CVal} (h : a.Fresh k) (h' : a.Fresh k') :
    a.rename (Equiv.swap k k') = a :=
  CVal.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> assumption

/-- The swap of two levels fixes an environment fresh for both. -/
theorem CEnv.swap_eq_self {k k' : Nat} {σ : CEnv} (h : σ.Fresh k) (h' : σ.Fresh k') :
    σ.rename (Equiv.swap k k') = σ :=
  CEnv.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> assumption

/-- **The swap argument**: in a frame whose local types mention no rigid
variable, swapping two levels renames a derivation in the same frame, with the
same size. -/
theorem DerivesS.swap {W Δ f s} (h : DerivesS W Δ f s) (hloc : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (k k' : Nat) : DerivesS W Δ (f.rename (Equiv.swap k k')) s := by
  have hΔ : Δ.rename (Equiv.swap k k') = Δ :=
    Ctx.rename_eq_self fun j _ i l hil => (hloc i l hil).fresh (Nat.zero_le j)
  simpa only [hΔ] using h.rename (Equiv.swap k k').injective

/-- **A recorded codomain comparison at another fresh rigid.** The two
instantiations at `k : dx` of Π-like codes fresh for `k` and `k'`, and their
comparison, hold at `k' : dx` for the swapped results, with the same sizes. -/
theorem codomain_refresh {W Δ} (hloc : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {x y dx k k' bx by' s₄ s₅ s₆} (hx : x.Fresh k ∧ x.Fresh k') (hy : y.Fresh k ∧ y.Fresh k')
    (hdx : dx.Fresh k ∧ dx.Fresh k')
    (h₄ : DerivesS W Δ (.inst x (.rigidVar k dx) bx) s₄) (h₅ : DerivesS W Δ (.inst y (.rigidVar k dx) by') s₅)
    (h₆ : DerivesS W Δ (.conv bx by') s₆) :
    DerivesS W Δ (.inst x (.rigidVar k' dx) (bx.rename (Equiv.swap k k'))) s₄ ∧
      DerivesS W Δ (.inst y (.rigidVar k' dx) (by'.rename (Equiv.swap k k'))) s₅ ∧
      DerivesS W Δ (.conv (bx.rename (Equiv.swap k k')) (by'.rename (Equiv.swap k k'))) s₆ := by
  have r₄ := h₄.swap hloc k k'
  have r₅ := h₅.swap hloc k k'
  have r₆ := h₆.swap hloc k k'
  simp only [Form.rename, CVal.rename_rigidVar, Equiv.swap_apply_left, CVal.swap_eq_self hx.1 hx.2,
    CVal.swap_eq_self hy.1 hy.2, CVal.swap_eq_self hdx.1 hdx.2] at r₄ r₅ r₆
  exact ⟨r₄, r₅, r₆⟩

end Kernel.Proof.Nbe
