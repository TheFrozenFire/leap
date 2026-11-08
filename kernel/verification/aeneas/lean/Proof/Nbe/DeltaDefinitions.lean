import Proof.Nbe.HeadComparisonBC
import Proof.Nbe.DeltaActions

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Definition comparison tries the rank-preferred side, then both sides if needed. -/
noncomputable def definitionAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let view ← nbe.Engine.view self
  let dx ← nbe.View.is_definition view x
  let dy ← nbe.View.is_definition view y
  if dx then
    if dy then
      let rx ← nbe.View.delta_rank view x
      let ry ← nbe.View.delta_rank view y
      let (same, en) ← nbe.Engine.same_head self x y
      if same then andAction (reduceBothAction fs) (reduceBothAction fs) en x y
      else
        let eq ← Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU8 core.cmp.PartialEqU32 rx ry
        if eq then andAction (reduceBothAction fs) (reduceBothAction fs) en x y
        else
          let gt ← Pair.Insts.CoreCmpPartialOrdPair.gt core.cmp.PartialOrdU8 core.cmp.PartialOrdU32 rx ry
          if gt then andAction (reduceAction fs true) (reduceBothAction fs) en x y
          else andAction (reduceAction fs false) (reduceBothAction fs) en x y
    else reduceAction fs true self x y
  else if dy then reduceAction fs false self x y
  else passAction self x y

/-- Rank selection preserves both the preferred and the fallback reduction certificates. -/
theorem definitionAction_spec {W names fs} (ih : CoreSpec W names fs) :
    ActionContract W names (definitionAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold definitionAction at hc
  obtain ⟨view, _, hc⟩ := bind_eq_ok hc
  obtain ⟨dx, _, hc⟩ := bind_eq_ok hc
  obtain ⟨dy, _, hc⟩ := bind_eq_ok hc
  have hl := reduceAction_spec ih true
  have hr := reduceAction_spec ih false
  have hb := reduceBothAction_spec ih
  have run0 : ∀ action, ActionContract W names action → action self x y = ok out →
      EnginePost W names G Δ self (actionOut out)
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b) := by
    intro action hs hc
    exact hs self x y out hc G Δ a b hi hx hy hba hbb hux huy
  cases dx with
  | false =>
    cases dy
    · exact run0 _ (passAction_spec W names) hc
    · exact run0 _ hr hc
  | true =>
    cases dy with
    | false => exact run0 _ hl hc
    | true =>
      obtain ⟨rx, _, hc⟩ := bind_eq_ok hc
      obtain ⟨ry, _, hc⟩ := bind_eq_ok hc
      obtain ⟨⟨same, en⟩, hcall, hc⟩ := bind_eq_ok hc
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, _⟩ := NeedsBC.sameHeadGeneral_spec W names self x y same en hcall G Δ a b hi hx hy hux huy
      have run : ∀ action, ActionContract W names action → action en x y = ok out →
          EnginePost W names G Δ self (actionOut out)
            (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b) := by
        intro action hs hc
        exact convStep_prepend hx hy hg1 hf1 hs1
          (hs en x y out hc G1 Δ1 a b hi1 (hx.mono hs1) (hy.mono hs1)
            (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
            (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy))
      dsimp! at hc
      split at hc
      · exact run _ (andAction_spec hb hb) hc
      · obtain ⟨eq, _, hc⟩ := bind_eq_ok hc
        split at hc
        · exact run _ (andAction_spec hb hb) hc
        · obtain ⟨gt, _, hc⟩ := bind_eq_ok hc
          split at hc
          · exact run _ (andAction_spec hl hb) hc
          · exact run _ (andAction_spec hr hb) hc

end Kernel.Proof.Nbe
