import Proof.Nbe.NatPrimitiveBE
import Proof.Nbe.ReductionReads
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Predecessor recognition returns a literal predecessor or the successor's stored argument. -/
theorem NeedsBC.natPredecessor_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.NatPredecessorSpec W names := by
  intro self v result en hc G Δ a hi hr hb hu
  have finishNone (h : (result, en) = (none, self)) :
      EnginePost W names G Δ self (.Ok result, en) (fun d g R r =>
        ∀ v', r = some v' → ValOut a.Below (G.handles.val v)
          (fun _ b => natPred W a = some b) d g R v') := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun r hr v' hv' => by cases hr; cases hv'⟩
  unfold nbe.Engine.nat_predecessor at hc
  cases hr with
  | @nat _ idx k hv hn =>
    obtain ⟨num, hnum, hk⟩ := hn
    let n := alloc.sync.Arc.deref num
    change k = (alloc.sync.Arc.deref num).val at hk
    obtain ⟨view, hview, hval⟩ := engine_view_val hv
    cases Result.ok_injective hview
    simp only [hview, hval, bind_ok, lift,
      alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, U32.cast_Usize_val_eq,
      alloc.vec.Vec.getElem?_Nat_eq, hnum,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero] at hc
    split at hc
    · exact finishNone (Result.ok_injective hc).symm
    · rename_i hnz
      have hpos : 1 ≤ n.val := by simp only [decide_eq_true_eq] at hnz; change ¬ n.val = 0 at hnz; omega
      dsimp only [n] at hpos
      simp only [bind_ok, num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one,
        Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec, hpos, ite_true] at hc
      obtain ⟨⟨pred, en1⟩, hp, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      obtain ⟨G1, Δ1, hg, hf, hi1, hx, hq⟩ := NeedsBE.nat_spec W names self _ pred en hp G Δ hi
      refine ⟨G1, Δ1, hg, hf, hi1, hx, fun r hr v' hv' => ?_⟩
      cases hr
      cases Option.some.inj hv'
      obtain ⟨hpred, ho⟩ := hq pred rfl
      refine ⟨_, hpred, fun _ _ => trivial, ?_, fun _ _ _ _ _ => ?_⟩
      · rw [ho]; exact .independent _
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        simp [← hk, hm, natPred]
  | @neutral _ head sp ch es hv hh hsp =>
    obtain ⟨view, hview, hval⟩ := engine_view_val hv
    cases Result.ok_injective hview
    simp only [hview, hval, bind_ok] at hc
    cases hh with
    | rigid ht => exact finishNone (Result.ok_injective hc).symm
    | loc hl ht => exact finishNone (Result.ok_injective hc).symm
    | @const c levels cl us hn hl =>
      cases cl <;> dsimp! at hc
      all_goals try exact finishNone (Result.ok_injective hc).symm
      simp only [option_u32_eq, bind_ok] at hc
      split at hc
      · rename_i hsucc
        obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
        split at hc
        · rename_i hone
          obtain ⟨proj, hproj, hc⟩ := bind_eq_ok hc
          split at hc
          · exact finishNone (Result.ok_injective hc).symm
          · rename_i hnoproj
            obtain ⟨args, hargs, hc⟩ := bind_eq_ok hc
            obtain ⟨arg, harg, hc⟩ := bind_eq_ok hc
            cases Result.ok_injective hc
            have hlen' := spine_len_spec hi.store.spines hsp hlen
            have hproj' := (has_projections_spec hi.store.spines hsp hproj).mp (by simpa using hnoproj)
            have hes : ∃ ca, es = [.app ca] := by
              have hlength : es.length = 1 := by simpa [hone] using hlen'.symm
              obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlength
              obtain ⟨ca, hca⟩ := hproj' e (by simp [he])
              exact ⟨ca, by rw [he, hca]⟩
            obtain ⟨ca, rfl⟩ := hes
            obtain ⟨node, av, hne, hnode, hparent, he, hra⟩ := spine_reads_singleton hsp
            have hargs' := args_singleton_spec hne hnode hparent he hargs
            have harg' : arg = av := by
              have hlist : args.data.slice.val = [av] := hargs'
              simp [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index, Slice.index_usize, hlist] at harg
              exact harg.symm
            subst arg
            obtain ⟨slot, hslot, hsl⟩ := Option.map_eq_some_iff.mp hv
            have hslotOrigins := hi.handles.slots v slot hslot
            rw [hsl] at hslotOrigins
            have horigin := ((hi.handles.spines sp node hne hnode).2.2 av he).2.trans hslotOrigins.2.1
            have hknown : W.known.nat_succ = some c := by
              rw [hi.world.known]; exact (of_decide_eq_true hsucc).symm
            exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun r hr v' hv' => by
              cases hr; cases Option.some.inj hv'
              exact ⟨ca, hra, fun _ h => h.2.1, horigin,
                fun _ _ _ _ _ => by simp [natPred, hknown]⟩⟩
        · exact finishNone (Result.ok_injective hc).symm
      · exact finishNone (Result.ok_injective hc).symm
  | lam hv he | pi hv he | lamType hv hd he | sort hv hl | str hv | unused hv =>
    obtain ⟨view, hview, hval⟩ := engine_view_val hv
    cases Result.ok_injective hview
    simp only [hview, hval, bind_ok] at hc
    exact finishNone (Result.ok_injective hc).symm

end Kernel.Proof.Nbe
