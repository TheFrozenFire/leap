import Proof.Nbe.ConversionEffects
import Proof.Nbe.ReductionMajor
import Aeneas.Std.RangeIter

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful range step identifies its yielded index and successor. -/
theorem range_usize_next {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    match o with
    | none => iter.end.val ≤ iter.start.val
    | some f => f = iter.start ∧ f.val < iter.end.val ∧
        iter'.start.val = f.val + 1 ∧ iter'.end = iter.end := by
  have hs := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl)
    (by intro a b; simp [core.cmp.impls.PartialOrdUsize.lt]) iter
  rw [h, WP.spec_ok] at hs
  split at hs
  · obtain ⟨⟨rfl, hstart⟩, hend⟩ := hs
    exact ⟨rfl, by assumption, hstart, hend⟩
  · obtain ⟨⟨rfl, _⟩, _⟩ := hs
    omega

/-- Structure-eta field comparison derives conversion of every remaining
projection against its constructor argument. -/
theorem conv_structure_eta_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_structure_eta_loop W names (Proof.Core.body fs) := by
  intro iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3
    out h G Δ X vs key o hi hx hb hu hk ho hargs hend hlen hfields hnm
  dsimp only [Proof.Core.conv_structure_eta_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter'⟩, hnext, h⟩ := bind_eq_ok h
  have hstep := range_usize_next hnext
  cases next with
  | none =>
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    cases Result.ok_injective h
    have hdrop : vs.drop (params.val + iter.start.val) = [] := by
      apply List.drop_eq_nil_iff.mpr
      rw [hlen]
      rw [hend] at hstep
      omega
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, ?_⟩
    intro b hr ht
    cases hr
    rw [hdrop]
    exact fun _ _ _ _ _ => .etaConvNil
  | some f =>
    obtain ⟨hf, hbound, hstart, hend'⟩ := hstep
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨i, hcast, h⟩ := bind_eq_ok h
    have hiv : i.val = f.val := by
      simp only [lift, Result.ok.injEq] at hcast
      rw [← hcast, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 f]
      rw [hend] at hbound
      apply lt_of_lt_of_le hbound
      change fields.val ≤ 4294967296
      have hfields' : fields.val ≤ 4294967295 := by simpa [U32.max, U32.numBits] using hfields
      omega
    obtain ⟨⟨rp, en1⟩, hproject, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
      ih.project self x induct i _ hproject G Δ X hi hx (hb _ hk) (hu _ ho) hnm
    cases rp with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok p =>
      obtain ⟨P, hp, hbp, hup, hatp⟩ := hq1 p rfl
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨idx, hadd, h⟩ := bind_eq_ok h
      have hidx : idx.val = params.val + f.val := by
        have hs := UScalar.add_equiv params f
        rw [hadd] at hs
        exact hs.2.1
      have hidxbound : idx.val < vs.length := by rw [hidx, hlen]; rw [hend] at hbound; omega
      have hargbound : idx.val < args.data.val.length := by rw [hargs.length_eq]; exact hidxbound
      obtain ⟨arg, hindex, h⟩ := bind_eq_ok h
      have hindexSpec := Model.smallvec_index_usize_spec (ArrayT8.Insts.SmallvecArray nbe.V)
        args idx hargbound
      rw [hindex, WP.spec_ok] at hindexSpec
      obtain ⟨ha, hba, hua⟩ := hargs.get hargbound hidxbound
      simp only [List.get_eq_getElem] at ha hba hua
      rw [← hindexSpec] at ha hua
      obtain ⟨⟨rc, en2⟩, hconv, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
        ih.conv en1 p arg _ hconv G1 Δ1 P vs[idx.val] hi1 hp (ha.mono hs1)
          (by rw [hf1.depth]; exact hbp _ (hb _ hk))
          (by rw [hf1.depth]; exact hba _ hk)
          (hup _ (hf1.allows (hu _ ho)))
          (hg1.usableVal hf1 ha (hua _ ho))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases rc with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
      | Ok same =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · rename_i hsame
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
            ih.conv_structure_eta_loop iter' en2 x y c sp induct params fields tx ty args e s s1 e1
              s2 s3 e2 s4 s5 e3 out h G2 Δ2 X vs key o hi2 (hx.mono hs02) hb
              (by
                obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
                rw [hg02.vals x slot hslot]
                exact hu)
              (by rw [hf02.depth]; exact hk) (hf02.allows ho)
              ((hargs.grow hs1 hg1).grow hs2 hg2) (hend'.trans hend) hlen hfields (hnm.imp fun _ h => (hs1.trans hs2).cname h)
          refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, ?_⟩
          intro b hr ht
          have hatp' := (((hatp.evidence trivial).grow hg2.locals).grow hg3.locals).restrict hu
          have huP : UsableBy o (G1.handles.val p) := hup.trans hu
          have huA : UsableBy o (G1.handles.val arg) := by
            obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome ha)
            rw [hg1.vals arg slot hslot]
            exact hua
          have hatc := (((hq2 same rfl hsame).conversionEvidence).grow hg3.locals).restrict
            (LocalOrigin.Refines.join huP huA)
          have hatt := hq3 b hr ht
          intro Δ'' hcur hoa hps hscope
          have hproj := hatp' Δ'' hcur hoa
          have hcompare := hatc Δ'' hcur hoa
          have htail := hatt Δ'' hcur hoa hps hscope
          rw [hf] at hiv hidx
          have hcons := List.drop_eq_getElem_cons hidxbound
          simp only [hidx] at hcons hcompare
          rw [hcons]
          have htail' : Derives W Δ'' (.etaConvFields X induct (iter.start.val + 1)
              (vs.drop (params.val + iter.start.val + 1))) := by
            simpa only [hf, hstart, Nat.add_assoc] using htail
          obtain ⟨dir, hf, hr⟩ := ConvD.oriented hcompare
          exact .etaConvCons (dir := dir) (by simpa only [hiv] using hproj) hf hr htail'
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun b hr ht => by cases hr; contradiction⟩

end Kernel.Proof.Nbe
