import Proof.Nbe.Reduction
import Proof.Nbe.ReductionReads

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Numeral recognition accounts for each successor traversed by the loop. -/
theorem as_nat_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.as_nat_loop W names (Proof.Core.body fs) := by
  intro v self succs out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.as_nat_loop, Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg, hfg, hinv1, hx, hq⟩ := ih.whnf self v _ hw G Δ a hinv ha hb hu
  cases r with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg, hfg, hinv1, hx, fun _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨b, hr, hsc, hus, hat⟩ := hq val rfl
    dsimp! at h
    suffices post : EnginePost W names G1 Δ1 en out (fun d g _ o =>
        ∀ n, o = some n → ∃ k, Spec.NatReads n (k + succs.val) ∧
          AtOrigin g (G1.handles.val val) d fun d' => Derives W d' (.asNat b k)) by
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ := post
      refine ⟨G2, Δ2, hg.trans hg2 hx, hfg.trans hfg2, hinv2, hx.trans hx2, fun o ho n hn => ?_⟩
      obtain ⟨k, hk, hat2⟩ := hq2 o ho n hn
      have hat1 := (hat.grow hg2.locals).frameGrows hfg2
      exact ⟨k, hk, fun d hd hu hp hs => asNat_whnf (hat1 d hd hu hp hs)
        (hat2 d hd (hus d hu) hp hs)⟩
    have finishNone (hret : out = (.Ok none, en)) : EnginePost W names G1 Δ1 en out
        (fun d g _ o => ∀ n, o = some n → ∃ k, Spec.NatReads n (k + succs.val) ∧
          AtOrigin g (G1.handles.val val) d fun d' => Derives W d' (.asNat b k)) := by
      subst out
      exact ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _,
        fun _ ho _ hn => by cases ho; cases hn⟩
    cases hr with
    | @nat _ i k hv hn =>
      obtain ⟨num, hnum, hk⟩ := hn
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok, lift,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, U32.cast_Usize_val_eq,
        alloc.vec.Vec.getElem?_Nat_eq, hnum, Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec] at h
      cases Result.ok_injective h
      refine ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _,
        fun o ho n hn => ?_⟩
      cases ho
      cases hn
      exact ⟨k, by simpa [Spec.NatReads] using congrArg (· + succs.val) hk,
        fun _ _ _ _ _ => .asLit .whnfRefl⟩
    | @neutral _ head sp ch es hv hh hsp =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at h
      cases hh with
      | rigid ht =>
        dsimp! at h
        exact finishNone (Result.ok_injective h).symm
      | loc hl ht =>
        dsimp! at h
        exact finishNone (Result.ok_injective h).symm
      | @const c levels cl us hlevels =>
        cases cl <;> dsimp! at h
        all_goals try exact finishNone (Result.ok_injective h).symm
        simp only [option_u32_eq, bind_ok] at h
        by_cases hzall : some c = en.known.nat_zero ∧ sp = 0#u32
        · obtain ⟨hz, hzsp⟩ := hzall
          simp only [hz, hzsp, decide_true, ite_true, bind_ok] at h
          repeat' (first | dsimp! at h | simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, bind_ok] at h)
          cases Result.ok_injective h
          have hnil : es = [] := by
            rw [hzsp] at hsp
            cases hsp with
            | nil => rfl
            | snoc hne => exact absurd rfl hne
          subst es
          have hzero' : W.known.nat_zero = some c := by
            rw [hinv1.world.known]
            exact hz.symm
          refine ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _,
            fun o ho n hn => ?_⟩
          cases ho
          cases hn
          exact ⟨0, by simp [Spec.NatReads], fun _ _ _ _ _ => .asZero .whnfRefl hzero'⟩
        · split at h <;> rename_i hz
          all_goals try
            have hspne : sp ≠ 0#u32 := fun hs => hzall ⟨of_decide_eq_true hz, hs⟩
            rw [ite_eq_right hspne] at h
          all_goals
            repeat' (first | dsimp! at h | simp only [bind_ok] at h)
            split at h
            · rename_i hsucc
              obtain ⟨len, hlen, h⟩ := bind_eq_ok h
              split at h
              · rename_i hone
                obtain ⟨proj, hproj, h⟩ := bind_eq_ok h
                split at h
                · exact finishNone (Result.ok_injective h).symm
                · rename_i hnoproj
                  obtain ⟨succs', hsuccs, h⟩ := bind_eq_ok h
                  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                  obtain ⟨arg, harg, h⟩ := bind_eq_ok h
                  have hlen' := spine_len_spec hinv1.store.spines hsp hlen
                  have hproj' := (has_projections_spec hinv1.store.spines hsp hproj).mp (by simpa using hnoproj)
                  have hes : ∃ ca, es = [.app ca] := by
                    have hlength : es.length = 1 := by simpa [hone] using hlen'.symm
                    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlength
                    obtain ⟨ca, hca⟩ := hproj' e (by simp [he])
                    exact ⟨ca, by rw [he, hca]⟩
                  obtain ⟨ca, rfl⟩ := hes
                  obtain ⟨node, av, hne, hn, hp, he, hra⟩ := spine_reads_singleton hsp
                  have hargs' := args_singleton_spec hne hn hp he hargs
                  have harg' : arg = av := by
                    have hlist : args.data.slice.val = [av] := hargs'
                    simp [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
                      Slice.index_usize, hlist] at harg
                    exact harg.symm
                  subst arg
                  have hb' : ca.Below Δ1.depth := by
                    have hb0 := hsc _ hb
                    rw [hfg.depth]
                    exact hb0.2.1
                  have huse : G1.UsableVal Δ1 av := by
                    obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
                    have ho := hinv1.handles.slots val slot hs
                    rw [hsl] at ho
                    have hn0 := hinv1.handles.spines sp node hne hn
                    exact (hn0.2.2 av he).2 _ (ho.2.1 _ (hus _ (hfg.usable hu)))
                  obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
                    ih.as_nat_loop av en succs' out h G1 Δ1 ca hinv1 hra hb' huse
                  have hsuccs' : succs'.val = succs.val + 1 := by
                    have he := UScalar.add_equiv succs 1#u64
                    rw [hsuccs] at he
                    simpa using he.2.1
                  have hsuc : W.known.nat_succ = some c := by
                    rw [hinv1.world.known]
                    exact (of_decide_eq_true hsucc).symm
                  obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
                  have ho := hinv1.handles.slots val slot hs
                  rw [hsl] at ho
                  have href := ((hinv1.handles.spines sp node hne hn).2.2 av he).2.trans ho.2.1
                  refine ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, fun o ho n hn => ?_⟩
                  obtain ⟨k, hk, hatk⟩ := hq2 o ho n hn
                  exact ⟨k + 1, by simpa only [hsuccs', Nat.add_assoc, Nat.add_comm 1] using hk,
                    ((hatk.restrict href).mono fun _ hk => .asSucc .whnfRefl hsuc hk)⟩
              · exact finishNone (Result.ok_injective h).symm
            · exact finishNone (Result.ok_injective h).symm
    | lam hv he | pi hv he | lamType hv hd he | sort hv hl | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at h
      exact finishNone (Result.ok_injective h).symm

/-- Numeral recognition starts with an empty successor accumulator. -/
theorem as_nat_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.as_nat W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.as_nat, Proof.Core.body] at h
  obtain ⟨G', Δ', hg, hfg, hinv', hx, hq⟩ :=
    ih.as_nat_loop v self 0#u64 out h G Δ a hinv ha hb hu
  refine ⟨G', Δ', hg, hfg, hinv', hx, fun o ho b hb => ?_⟩
  obtain ⟨k, hk, hat⟩ := hq o ho b hb
  exact ⟨k, by simpa using hk, hat⟩

end Kernel.Proof.Nbe
