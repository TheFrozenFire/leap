import Proof.Nbe.ElimsBE
import Proof.Nbe.ApplyFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Elimination batching and projection preparation preserve the common reachable-local prefix. -/
theorem apply_elims_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hwhnfp : NeedsBE.WhnfFootprintSpec W names fs) :
    Contract.apply_elims_loop_footprint W names (Proof.Core.body fs) := by
  intro iter self f args out h G Δ a xs es o hinv ha has hes hba hbxs hbes huo huf huxs hues n hp hap hxp hep
  dsimp only [Proof.Core.apply_elims_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    cases Result.ok_injective hnext
    have hdrop : iter.slice.val.drop iter.i = iter.slice[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hes
    generalize hitem : iter.slice[iter.i] = elim at h hes hdrop
    cases hes with
    | @cons elim ce rest cs he hes =>
      obtain ⟨s, hstep, h⟩ := bind_eq_ok h
      have hues' : ∀ v, nbe.Elim.App v ∈ iter.slice.val.drop (iter.i + 1) →
          (G.handles.val v).Refines o := fun v hv => hues v (hdrop ▸ List.mem_cons_of_mem _ hv)
      cases he with
      | @app arg b hb =>
        obtain ⟨args1, hpush, hstep⟩ := bind_eq_ok hstep
        have hargs1 : args1.data.val = args.data.val ++ [arg] := by
          unfold smallvec.SmallVec.push at hpush
          obtain ⟨data, hd, hpush⟩ := bind_eq_ok hpush
          cases Result.ok_injective hpush
          exact Levels.vec_push_val hd
        cases Result.ok_injective hstep
        exact ih.apply_elims_loop_footprint _ self f args1 out h G Δ a (xs ++ [b]) _ o hinv ha
          (by rw [hargs1]; exact readsVals_snoc has hb) hes hba
          (by intro b hm; rcases List.mem_append.mp hm with hm | hm
              · exact hbxs b hm
              · obtain rfl := List.mem_singleton.mp hm; exact hbes.1)
          hbes.2 huo huf
          (by intro v hv; rw [hargs1] at hv; rcases List.mem_append.mp hv with hv | hv
              · exact huxs v hv
              · obtain rfl := List.mem_singleton.mp hv; exact hues _ (by rw [hdrop]; simp)) hues'
          n hp hap (by intro b hm; rcases List.mem_append.mp hm with hm | hm
                       · exact hxp b hm
                       · obtain rfl := List.mem_singleton.mp hm; exact hep.1) hep.2
      | @proj k i hnm =>
        obtain ⟨slice, hslice, hstep⟩ := bind_eq_ok hstep
        cases Result.ok_injective hslice
        obtain ⟨⟨r, self1⟩, hmany, hstep⟩ := bind_eq_ok hstep
        obtain ⟨hfp1, hp1, hpr1⟩ := ih.apply_many_footprint self f _ _ hmany G Δ a xs o
          hinv ha has hba hbxs huo huf huxs n hp hap hxp
        obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
          ih.apply_many self f _ _ hmany G Δ a xs o hinv ha has hba hbxs huo huf huxs
        cases r with
        | Err err =>
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨hfp1, hp1, fun _ h => by cases h⟩
        | Ok val =>
          obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
          obtain ⟨b0, hb0, hbp⟩ := hpr1 val rfl
          have heq := Reads.functional hb0 hb
          subst b0
          obtain ⟨args1, hclear, hstep⟩ := bind_eq_ok hstep
          have hargs1 : args1.data.val = [] := by cases Result.ok_injective hclear; rfl
          obtain ⟨view, hv, hstep⟩ := bind_eq_ok hstep
          obtain ⟨red, hred, hstep⟩ := bind_eq_ok hstep
          obtain ⟨prep, hprep, hstep⟩ := bind_eq_ok hstep
          have after : ∀ (self2 : nbe.Engine) val2 G2 Δ2 b',
              GhostExtends G1 G2 (Rd.ofEngine names self1) → FrameGrows Δ1 Δ2 → Inv W G2 Δ2 names self2 →
              StoreExtends (Rd.ofEngine names self1) (Rd.ofEngine names self2) →
              ReadsVal (Rd.ofEngine names self2) val2 b' → b'.Below Δ2.depth →
              (G2.handles.val val2).Refines o → LocalFootprint n self1 self2 → b'.LocalPrefix W n →
              prep = Sum.inl (self2, val2, { iter with i := iter.i + 1 }) → PrefixPost W names n self out := by
            intro self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 hr hbr hu hfp2 hbp' heq
            subst prep
            obtain ⟨⟨rproj, self3⟩, hproject, hstep⟩ := bind_eq_ok hstep
            obtain ⟨hfp3, hp3, hpr3⟩ := ih.project_footprint self2 val2 k i _ hproject G2 Δ2 b'
              hinv2 hr hbr (hu _ ((hf1.trans hf2).allows huo)) (hnm.imp fun _ h => (hx1.toStoreExtends.trans hx2).cname h) n hinv2.prefixes hbp'
            obtain ⟨G3, Δ3, hg3, hf3, hinv3, hx3, hq3⟩ :=
              ih.project self2 val2 k i _ hproject G2 Δ2 b' hinv2 hr hbr (hu _ ((hf1.trans hf2).allows huo)) (hnm.imp fun _ h => (hx1.toStoreExtends.trans hx2).cname h)
            cases rproj with
            | Err err =>
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨hfp1.trans (hfp2.trans hfp3), hp3, fun _ h => by cases h⟩
            | Ok val3 =>
              cases Result.ok_injective hstep
              obtain ⟨c, hc, hscc, huc, hatc⟩ := hq3 val3 rfl
              obtain ⟨c0, hc0, hcp⟩ := hpr3 val3 rfl
              have heq := Reads.functional hc0 hc
              subst c0
              have hge := hg1.trans (hg2.trans hg3 hx2) hx1
              have hxe := hx1.toStoreExtends.trans (hx2.trans hx3.toStoreExtends)
              obtain ⟨hfp4, hp4, hpr4⟩ := ih.apply_elims_loop_footprint _ self3 val3 args1 out h
                G3 Δ3 c [] _ o hinv3 hc (by rw [hargs1]; exact .nil) (readsElims_mono hes hxe)
                (by rw [hf3.depth]; exact hscc _ hbr) (by simp)
                (by rw [hf3.depth, hf2.depth, hf1.depth]; exact hbes)
                ((hf1.trans (hf2.trans hf3)).allows huo) (huc.trans hu) (by rw [hargs1]; simp)
                (readsElims_origins hge hes hues') n hp3 hcp (by simp) hep
              exact ⟨hfp1.trans (hfp2.trans (hfp3.trans hfp4)), hp4, hpr4⟩
          cases red with
          | false =>
            exact after self1 val G1 Δ1 b (.refl _ _) (.refl _) hinv1 (.refl _) hb
              (by rw [hf1.depth]; exact hscb _ ⟨hba, hbxs⟩) hub (.refl _ _) hbp
              (Result.ok_injective hprep).symm
          | true =>
            obtain ⟨⟨rwhnf, self2⟩, hwhnf, hprep⟩ := bind_eq_ok hprep
            have hbb : b.Below Δ1.depth := by rw [hf1.depth]; exact hscb _ ⟨hba, hbxs⟩
            have hub1 := hub _ (hf1.allows huo)
            obtain ⟨hfp2, hp2, hpr2⟩ := hwhnfp self1 val _ hwhnf G1 Δ1 b hinv1 hb hbb hub1 n hp1 hbp
            obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
              ih.whnf self1 val _ hwhnf G1 Δ1 b hinv1 hb hbb hub1
            cases rwhnf with
            | Err err =>
              cases Result.ok_injective hprep
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨hfp1.trans hfp2, hp2, fun _ h => by cases h⟩
            | Ok val2 =>
              obtain ⟨b', hb', hscb', hub', hatb'⟩ := hq2 val2 rfl
              obtain ⟨b0, hb0, hbp0⟩ := hpr2 val2 rfl
              have heq := Reads.functional hb0 hb'
              subst b0
              exact after self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 hb'
                (by rw [hf2.depth]; exact hscb' _ hbb) (hub'.trans hub) hfp2 hbp0
                (Result.ok_injective hprep).symm
  · rename_i hge
    cases Result.ok_injective hnext
    have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by
      have hlen : iter.slice.len.val = iter.slice.val.length := by simp [Slice.len]
      omega)
    rw [hdrop] at hes
    cases hes
    obtain ⟨slice, hslice, h⟩ := bind_eq_ok h
    cases Result.ok_injective hslice
    exact ih.apply_many_footprint self f _ out h G Δ a xs o hinv ha has hba hbxs huo huf huxs n hp hap hxp

end Kernel.Proof.Nbe
