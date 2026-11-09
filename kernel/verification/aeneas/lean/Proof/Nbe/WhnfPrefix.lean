import Proof.Nbe.PrefixContracts
import Proof.Nbe.MemoPrefixSlots
import Proof.Nbe.Reduction
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Weak-head iteration composes step footprints and replays only prefix-bounded memos. -/
theorem whnf_loop_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (step : StepPrefixContract W names (Proof.Core.step fs))
    (loop : WhnfLoopPrefixContract W names (Proof.Core.whnf_loop fs)) :
    WhnfLoopPrefixContract W names (Proof.Core.whnf_loop (Proof.Core.body fs)) := by
  intro self start cur mark env out h G Δ a hinv ha hb hu memos n hp hap
  obtain ⟨x, hx⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self) cur = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hcast := U32.cast_Usize_val_eq cur
  dsimp only [Proof.Core.whnf_loop, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hm : Memo slot.whnf = some slot.whnf := by
      simp [Memo, show slot.whnf ≠ nbe.NONE by simpa using hne]
    exact ⟨⟨.refl _ _, hp, fun _ hv => by
      cases hv
      exact (memos.whnf cur slot slot.whnf hs hm).replay ha hap⟩, memos⟩
  · simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := ih.step self cur _ he G Δ a hinv ha hb hu
    obtain ⟨foot1, prefixes1, memos1, bounded1⟩ :=
      step self cur _ he G Δ a hinv ha hb hu memos n hp hap
    cases r with
    | Err err =>
      dsimp! at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨⟨foot1, prefixes1, fun _ hv => by cases hv⟩, memos1⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp! at h
        simp only [bind_ok] at h
        cases Result.ok_injective h
        exact ⟨⟨foot1, prefixes1, fun _ hv => by cases hv; exact ⟨a, ha.mono hx1.toStoreExtends, hap⟩⟩, memos1⟩
      | some next =>
        dsimp! at h
        obtain ⟨b, hr, hsc, hus, hat⟩ := hq1 (some next) rfl next rfl
        obtain ⟨b', hr', hbp⟩ := bounded1 next rfl
        cases Reads.functional hr hr'
        obtain ⟨x, hv⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self1) next = some x := by
          cases hr <;> exact ⟨_, by assumption⟩
        obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
        simp only [hv1, hv2, bind_ok] at h
        have finish : ∀ {out2}, ValuePrefixPost W names n self1 out2 →
            ValuePrefixPost W names n self out2 := by
          intro out2 safe
          exact ⟨⟨foot1.trans safe.1.1, safe.1.2⟩, safe.2⟩
        cases x <;> simp only [bind_ok, ite_true, Bool.false_eq_true, ite_false] at h
        all_goals first
          | (cases Result.ok_injective h
             apply finish
             exact ⟨⟨.refl _ _, prefixes1, fun _ hv => by cases hv; exact ⟨b, hr, hbp⟩⟩, memos1⟩)
          | (apply finish
             exact loop self1 start next mark env out h G1 Δ1 b hi1 hr
               (by rw [hf1.depth]; exact hsc _ hb) (hus _ (hf1.usable hu)) memos1 n prefixes1 hbp)

/-- Weak-head reduction replays bounded memos and records the bound supplied by its loop. -/
theorem whnf_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (loop : WhnfLoopPrefixContract W names (Proof.Core.whnf_loop fs)) :
    ValuePrefixContract W names (Proof.Core.whnf (Proof.Core.body fs)) := by
  intro self v out h G Δ a hinv ha hb hu memos n hp hap
  obtain ⟨x, hx⟩ : ∃ x, Rd.slotVal (Rd.ofEngine names self) v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  have hcast := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.whnf, Proof.Core.body] at h
  simp only [hv1, hv2, bind_ok] at h
  cases hv : slot.val <;> simp only [hv, bind_ok, ite_true, Bool.false_eq_true, ite_false] at h
  all_goals try
    cases Result.ok_injective h
    exact ⟨⟨.refl _ _, hp, fun _ hr => by cases hr; exact ⟨a, ha, hap⟩⟩, memos⟩
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    cases Result.ok_injective h
    have hm : Memo slot.whnf = some slot.whnf := by
      simp [Memo, show slot.whnf ≠ nbe.NONE by simpa using hne]
    exact ⟨⟨.refl _ _, hp, fun _ hr => by
      cases hr
      exact (memos.whnf v slot slot.whnf hs hm).replay ha hap⟩, memos⟩
  · obtain ⟨res, hl, h⟩ := bind_eq_ok h
    have safe := loop self v v nbe.NONE self.env res hl G Δ a hinv ha hb hu memos
    have semantic := ih.whnf_loop self v v nbe.NONE self.env res hl G Δ a hinv ha hb hu
    cases res with
    | inr out1 =>
      dsimp! at h
      cases Result.ok_injective h
      exact safe n hp hap
    | inl p =>
      obtain ⟨en, cur⟩ := p
      obtain ⟨G1, Δ1, hg, hf, hi1, hx1, hq⟩ := semantic
      obtain ⟨⟨foot, prefixes, result⟩, memos1⟩ := safe n hp hap
      obtain ⟨b, read, bounded⟩ := result cur rfl
      obtain ⟨slot1, hs1, _⟩ := Option.map_eq_some_iff.mp (hx1.vals v _ hx)
      have hs1' : en.s.vals.val[v.val]? = some slot1 := hs1
      dsimp! at h
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs1'] at h
      cases h
      have write := StoreExtends.whnfMemo (Rd.ofEngine names en) (UScalar.cast .Usize v) slot1
        (by rw [hcast]; exact hs1) cur
      have bound : MemoValuePrefix W (Rd.ofEngine names en) v cur := by
        refine ⟨a, b, ha.mono hx1, read, fun m within => ?_⟩
        obtain ⟨b', read', bounded'⟩ := (safe m hp within).1.2.2 cur rfl
        exact Reads.functional read' read ▸ bounded'
      refine ⟨⟨foot.trans (.of_eq rfl), prefixes.transfer write rfl rfl,
        fun r hr => ?_⟩, memos1.setWhnf hcast (by rw [hcast]; exact hs1) bound⟩
      cases hr
      exact ⟨b, read.mono write, bounded⟩

end Kernel.Proof.Nbe
