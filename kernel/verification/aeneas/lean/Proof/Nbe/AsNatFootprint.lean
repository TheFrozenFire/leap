import Proof.Nbe.ReductionNat
import Proof.Nbe.SortFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Numeral recognition preserves the prefix of the current successor-chain value. -/
def AsNatLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.V → nbe.Engine → U64 →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ count, ScalarFootprintContract W names (fun self v => f v self count)

/-- Each numeral-recognition iteration inspects only its reduced value and successor argument. -/
theorem as_nat_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (loop : AsNatLoopFootprintContract W names (Proof.Core.as_nat_loop fs)) :
    AsNatLoopFootprintContract W names (Proof.Core.as_nat_loop (Proof.Core.body fs)) := by
  intro count self v out call G Δ a inv read below usable n prefixes bounded
  dsimp only [Proof.Core.as_nat_loop, Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ := whnf self v _ reduced G Δ a inv read below usable n prefixes bounded
  cases r with
  | Err err =>
    dsimp! at call
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | Ok val =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
      ih.whnf self v _ reduced G Δ a inv read below usable
    obtain ⟨b, hb, scopeB, useB, _⟩ := result1 val rfl
    obtain ⟨b', hb', boundedB⟩ := result val rfl
    cases Reads.functional hb' hb
    dsimp! at call
    have finish (eq : out = (.Ok none, en)) :
        LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
      subst out
      exact ⟨foot, prefixes1⟩
    cases hb with
    | @nat _ i k hv hn =>
      obtain ⟨num, hnum, hk⟩ := hn
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok, lift,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, U32.cast_Usize_val_eq,
        alloc.vec.Vec.getElem?_Nat_eq, hnum, Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec] at call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1⟩
    | @neutral _ head sp ch es hv hh hsp =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at call
      cases hh with
      | rigid ht => dsimp! at call; exact finish (Result.ok_injective call).symm
      | loc hl ht => dsimp! at call; exact finish (Result.ok_injective call).symm
      | @const c levels cl us hlevels =>
        cases cl <;> dsimp! at call
        all_goals try exact finish (Result.ok_injective call).symm
        simp only [option_u32_eq, bind_ok] at call
        by_cases hzall : some c = en.known.nat_zero ∧ sp = 0#u32
        · obtain ⟨hz, hzsp⟩ := hzall
          simp only [hz, hzsp, decide_true, ite_true, bind_ok] at call
          repeat' (first | dsimp! at call | simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, bind_ok] at call)
          cases Result.ok_injective call
          exact ⟨foot, prefixes1⟩
        · split at call <;> rename_i hz
          all_goals try
            have hspne : sp ≠ 0#u32 := fun hs => hzall ⟨of_decide_eq_true hz, hs⟩
            rw [ite_eq_right hspne] at call
          all_goals
            repeat' (first | dsimp! at call | simp only [bind_ok] at call)
            split at call
            · obtain ⟨len, hlen, call⟩ := bind_eq_ok call
              split at call
              · rename_i hone
                obtain ⟨proj, hproj, call⟩ := bind_eq_ok call
                split at call
                · exact finish (Result.ok_injective call).symm
                · rename_i hnoproj
                  obtain ⟨count', _, call⟩ := bind_eq_ok call
                  obtain ⟨args, hargs, call⟩ := bind_eq_ok call
                  obtain ⟨arg, harg, call⟩ := bind_eq_ok call
                  have hlen' := spine_len_spec inv1.store.spines hsp hlen
                  have hproj' := (has_projections_spec inv1.store.spines hsp hproj).mp (by simpa using hnoproj)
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
                  have belowArg : ca.Below Δ1.depth := by
                    have hb0 := scopeB _ below
                    rw [frame1.depth]
                    exact hb0.2.1
                  have useArg : G1.UsableVal Δ1 av := by
                    obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
                    have ho := inv1.handles.slots val slot hs
                    rw [hsl] at ho
                    have hn0 := inv1.handles.spines sp node hne hn
                    exact (hn0.2.2 av he).2 _ (ho.2.1 _ (useB _ (frame1.usable usable)))
                  obtain ⟨foot2, prefixes2⟩ := loop count' en av out call G1 Δ1 ca inv1 hra belowArg
                    useArg n prefixes1 boundedB.2.1
                  exact ⟨foot.trans foot2, prefixes2⟩
              · exact finish (Result.ok_injective call).symm
            · exact finish (Result.ok_injective call).symm
    | lam hv he | pi hv he | lamType hv hd he | sort hv hl | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at call
      exact finish (Result.ok_injective call).symm

/-- Numeral recognition inherits the successor loop's footprint at count zero. -/
theorem as_nat_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (loop : AsNatLoopFootprintContract W names (Proof.Core.as_nat_loop fs)) :
    ScalarFootprintContract W names (Proof.Core.as_nat (Proof.Core.body fs)) :=
  loop 0#u64

end Kernel.Proof.Nbe
