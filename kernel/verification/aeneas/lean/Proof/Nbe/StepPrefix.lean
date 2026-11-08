import Proof.Nbe.PrefixContracts
import Proof.Nbe.MemoPrefixSlots
import Proof.Nbe.ReductionStepBody
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A step callback's prefix certificates survive the recursion guard and its error branch. -/
theorem guarded_step_prefix (W : World) (names : verified_arena.Arena env.NameKey)
    (inst : core.ops.function.FnOnce nbe.Engine.step.closure nbe.Engine
      (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine))
    (safe : StepClosurePrefixContract W names inst.call_once) :
    StepClosurePrefixContract W names (fun c self => nbe.Engine.guarded inst self c) := by
  intro head sp v self out call G Δ a inv view read below usable memos n prefixes bounded
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨depth', _, call⟩ := bind_eq_ok call
    obtain ⟨message, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, memos, fun _ he => by cases he⟩
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    have result := safe head sp v { self with depth } _ callback G Δ a
      (inv.control self.probe self.aborted depth) view read below usable memos n prefixes bounded
    obtain ⟨depth', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact result

/-- Head reduction replays bounded reducts and records the callback's prefix certificates. -/
theorem step_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (closure : StepClosurePrefixContract W names
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)) :
    StepPrefixContract W names (Proof.Core.step (Proof.Core.body fs)) := by
  intro self v out h G Δ a hinv ha hb hu memos n hp hap
  obtain ⟨x, hx⟩ : ∃ x, (Rd.ofEngine names self).slotVal v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  have hcast := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.step, Proof.Core.body] at h
  simp only [hv1, hv2, bind_ok] at h
  cases hval : slot.val <;> simp only [hval, bind_ok] at h
  all_goals try
    cases Result.ok_injective h
    exact ⟨.refl _ _, hp, memos, fun _ hv => by cases hv⟩
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i red hnone
    obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
    have failure : ∀ out1, choice = .inr out1 → StepPrefixPost W names n self out1 := by
      intro out1 choiceEq
      subst choice
      cases probe : self.probe with
      | none => simp only [probe] at hchoice; cases Result.ok_injective hchoice
      | some left =>
        simp only [probe] at hchoice
        split at hchoice
        · obtain ⟨message, _, hchoice⟩ := bind_eq_ok hchoice
          obtain ⟨_, _, hchoice⟩ := bind_eq_ok hchoice
          cases Result.ok_injective hchoice
          exact ⟨.refl _ _, hp, memos, fun _ hv => by cases hv⟩
        · obtain ⟨left', _, hchoice⟩ := bind_eq_ok hchoice
          cases Result.ok_injective hchoice
    cases choice with
    | inr out1 =>
      dsimp! at h
      cases Result.ok_injective h
      exact failure _ rfl
    | inl probe =>
      dsimp! at h
      obtain ⟨⟨r, en1⟩, hguard, h⟩ := bind_eq_ok h
      have hv : (Rd.ofEngine names self).slotVal v = some (.Neutral _ _) :=
        hx.trans (congrArg some hval)
      have safe := guarded_step_prefix W names
        { call_once := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs }
        closure _ _ v { self with probe } _ hguard G Δ a
        (hinv.control probe self.aborted self.depth) hv ha hb hu memos
      obtain ⟨foot, prefixes, memos1, bounded⟩ := safe n hp hap
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ :=
        guarded_step_spec W names
          { call_once := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs }
          ih.step_closure_call_once _ _ v { self with probe } _ hguard G Δ a
          (hinv.control probe self.aborted self.depth) hv ha hb hu
      cases r with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨foot, prefixes, memos1, fun _ hv => by cases hv⟩
      | Ok opt =>
        dsimp! at h
        obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
        have hstuckval := stuck_val hstuck
        obtain ⟨red, hred, h⟩ := bind_eq_ok h
        have hredval : red = opt.getD stuck := by
          cases opt <;>
            simp only [core.option.Option.map_or,
              nbe.Engine.step.closure_1.Insts.CoreOpsFunctionFnOnceTupleVU32.call_once, bind_ok] at hred <;>
            exact (Result.ok_injective hred).symm
        subst red
        obtain ⟨slot1, hs1, _⟩ := Option.map_eq_some_iff.mp (hx1.vals v _ hx)
        have hs1' : en1.s.vals.val[v.val]? = some slot1 := hs1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs1'] at h
        cases h
        have write := StoreExtends.redMemo (Rd.ofEngine names en1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hs1) (opt.getD stuck)
        have certificates : ∀ result, Memo (opt.getD stuck) = some result → result.val ≠ U32.max - 1 →
            MemoValuePrefix W (Rd.ofEngine names en1) v result := by
          intro result replay ordinary
          cases opt with
          | none =>
            have eq : stuck = result := (show stuck ≠ nbe.NONE ∧ stuck = result by simpa [Memo] using replay).2
            subst result
            exact (ordinary hstuckval).elim
          | some result' =>
            have eq : result' = result := (show result' ≠ nbe.NONE ∧ result' = result by simpa [Memo] using replay).2
            subst result
            obtain ⟨b, read, _⟩ := bounded result' rfl
            refine ⟨a, b, ha.mono hx1, read, fun m within => ?_⟩
            obtain ⟨b', read', bounded'⟩ := (safe m hp within).2.2.2 result' rfl
            exact Reads.functional read' read ▸ bounded'
        refine ⟨foot.trans (.of_eq rfl), prefixes.transfer write rfl rfl,
          memos1.setRed hcast (by rw [hcast]; exact hs1) certificates, fun result replay => ?_⟩
        exact (bounded result replay).mono write
  · cases Result.ok_injective h
    exact ⟨.refl _ _, hp, memos, fun _ hv => by cases hv⟩
  · rename_i red hnone hstuck
    cases Result.ok_injective h
    have memo : Memo slot.red = some slot.red := by
      have different : slot.red ≠ nbe.NONE := by
        intro eq
        apply hnone
        apply UScalar.eq_of_val_eq
        rw [eq]
        unfold nbe.NONE core.num.U32.MAX
        decide
      simp [Memo, different]
    have ordinary : slot.red.val ≠ U32.max - 1 := by
      intro eq
      apply hstuck
      apply UScalar.eq_of_val_eq
      change slot.red.val = 4294967294
      simpa [U32.max_eq] using eq
    exact ⟨.refl _ _, hp, memos, fun result replay => by
      cases replay
      exact (memos.red v slot slot.red hs memo ordinary).replay ha hap⟩

end Kernel.Proof.Nbe
