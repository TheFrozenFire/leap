import Proof.Nbe.ConversionEffects
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Conversion runs the guarded traversal and records its certified visited
 comparisons after the traversal reaches a verdict. -/
theorem conv_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hRecord : NeedsBC.RecordComparisonsSpec W names) :
    Contract.conv W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  dsimp only [Proof.Core.conv, Proof.Core.body] at h
  obtain ⟨visited, hnew, h⟩ := bind_eq_ok h
  have hempty : visited.data.val = [] := by
    simp only [smallvec.SmallVec.new, alloc.vec.Vec.new, bind_ok] at hnew
    cases Result.ok_injective hnew
    rfl
  obtain ⟨eager, heager, h⟩ := bind_eq_ok h
  obtain ⟨loopOut, hloop, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.conv_loop0 self x y x y visited eager self.env loopOut hloop G Δ a b hi hx hy hba hbb hux huy
      (by intro G' R' hg hs hc key hm; rw [hempty] at hm; cases hm)
  cases loopOut with
  | inr p =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun verdict hr => (hq1 verdict hr).1⟩
  | inl t =>
    obtain ⟨en1, curX, curY, keys, verdict⟩ := t
    simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter,
      bind_ok] at h
    obtain ⟨en2, hrecord, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hi2, hs2⟩ := hRecord ⟨keys.data.val⟩ en1 eager verdict en2 hrecord G1 Δ1 hi1
      ((hq1 verdict rfl).2 en1 curX curY keys verdict rfl)
    exact ⟨G1, Δ1, hg1, hf1, hi2, hs1.trans hs2, fun v hr ht => by
      cases hr
      exact (hq1 verdict rfl).1 ht⟩

end Kernel.Proof.Nbe
