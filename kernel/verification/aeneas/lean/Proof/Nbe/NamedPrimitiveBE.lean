import Proof.Nbe.ConstantPrimitiveBE
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Named construction composes level-list and constant interning. -/
theorem NeedsBE.named_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.NamedSpec W names := by
  intro self n levels v en hc G Δ us hi hn hus
  unfold nbe.Engine.named at hc
  obtain ⟨⟨l, en1⟩, hl, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := levelList_spec W names self levels l en1 hl G Δ us hi hus
  have hname : ∃ nm, Spec.CNameReads en1.env n nm := by
    rw [hi1.world.environment, ← hi.world.environment]
    exact hn
  obtain ⟨⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩, _⟩ :=
    NeedsBE.constant_spec W names en1 n l v en hc G1 Δ1 us hi1 hname (hq1 l rfl)
  refine ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hi2, hx1.trans hx2, ?_⟩
  intro r hr
  obtain ⟨c, hfit, hv, ho⟩ := hq2 r hr
  exact ⟨.neutral (.const n us c) [], hv, fun _ => by simp [CVal.Below, CHead.Below, CElim.BelowAll],
    ho, c, hfit, rfl⟩

end Kernel.Proof.Nbe
