import Proof.Nbe.ReductionIotaChoices

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The recursor-family gate returns the checked engine or an error exit. -/
noncomputable def iotaCheckChoice (fs : Proof.Core.Functions) (self : nbe.Engine)
    (k : Bool) (n : U32) (levels : nbe.List)
    (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V)
    (major_index : Usize) (major : nbe.V) :
    Result (Sum nbe.Engine (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) := do
  if k
  then ok (Sum.inl self)
  else
    do
    let s6 ←
      smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
        (ArrayT8.Insts.SmallvecArray nbe.V)
        (core.slice.index.SliceIndexRangeToUsizeSlice
        nbe.V) args
        { «end» := major_index }
    let (r3, self5) ←
      Proof.Core.major_premise fs self n
        levels s6
    match r3 with
    | core.result.Result.Ok val3 =>
      let (r4, self6) ←
        Proof.Core.value_type fs self5 val3
      match r4 with
      | core.result.Result.Ok val4 =>
        let (r5, self7) ←
          Proof.Core.sort_level fs self6 val4
        match r5 with
        | core.result.Result.Ok val5 =>
          let b2 ←
            term.Universes.positive
              self7.s.u val5
          if b2
          then ok (Sum.inl self7)
          else
            let (r6, self8) ←
              Proof.Core.checked_type fs self7
                major
            match r6 with
            | core.result.Result.Ok val6 =>
              let (r7, self9) ←
                Proof.Core.same_family_instance fs
                  self8 val6 val3
              match r7 with
              | core.result.Result.Ok val7
                =>
                if val7
                then ok (Sum.inl self9)
                else
                  let e ←
                    core.convert.IntoFrom.into
                      nbe.Failure.Insts.CoreConvertFromShared0Str
                      (toStr
                      "recursor constructor does not inhabit the major premise")
                  ok (Sum.inr
                    (core.result.Result.Err
                    e, self9))
              | core.result.Result.Err e =>
                ok (Sum.inr
                  (core.result.Result.Err
                  e, self9))
            | core.result.Result.Err e =>
              ok (Sum.inr
                (core.result.Result.Err e,
                self8))
        | core.result.Result.Err e =>
          ok (Sum.inr
            (core.result.Result.Err e,
            self7))
      | core.result.Result.Err e =>
        ok (Sum.inr (core.result.Result.Err
          e, self6))
    | core.result.Result.Err e =>
      ok (Sum.inr (core.result.Result.Err
        e, self5))

/-- The family gate derives the exact K, positive-universe, or checked-family rule. -/
theorem iotaCheckChoice_spec {W names fs} (ih : CoreSpec W names fs)
    {self k n levels args major_index major choice}
    (h : iotaCheckChoice fs self k n levels args major_index major = ok choice)
    {G Δ us codes M key o} (hi : Inv W G Δ names self)
    (hls : (Rd.ofEngine names self).LvlsReads levels us)
    (ha : ArgsIn (Rd.ofEngine names self) G key o args.data.val codes)
    (hm : ReadsVal (Rd.ofEngine names self) major M) (hbm : ScopedBy key M)
    (hum : (G.handles.val major).Refines o) (hb : key Δ.depth) (hu : o.Allows Δ) :
    match choice with
    | .inl en => EnginePost W names G Δ self (.Ok (), en)
        (fun d g _ _ => AtOrigin g o d fun d' =>
          Derives W d' (.iotaCheck k n us (codes.take major_index.val) M))
    | .inr out => NoReductPost W names G Δ self out := by
  unfold iotaCheckChoice at h
  cases k with
  | true =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ _ _ _ _ _ _ => .checkK⟩
  | false =>
    dsimp! at h
    obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
    obtain ⟨hprebound, hpreeq⟩ := smallvec_prefix hpre
    obtain ⟨⟨r1, en1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ :=
      ih.major_premise self n levels pre _ he G Δ us (codes.take major_index.val) key o
        hi hls hb hu (by rw [hpreeq]; exact List.forall₂_take _ ha)
    cases r1 with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hx1, fun _ hv => by cases hv⟩
    | Ok expected =>
      obtain ⟨E, hE, hbE, huE, hatE⟩ := hq1 expected rfl
      dsimp! at h
      obtain ⟨⟨r2, en2⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ :=
        (ih.value_type.exact) en1 expected _ hvt G1 Δ1 E hi1 hE (hbE _ (hf1.depth ▸ hb))
          (huE _ (hf1.usable hu))
      have hg12 := hg1.trans hg2 hx1
      have hx12 := hx1.trans hx2
      have hf12 := hf1.trans hf2
      cases r2 with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hf12, hi2, hx12, fun _ hv => by cases hv⟩
      | Ok sort =>
        obtain ⟨S, hS, hbS, huS, hatS⟩ := hq2 sort rfl
        dsimp! at h
        obtain ⟨⟨r3, en3⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩ :=
          ih.sort_level en2 sort _ hsort G2 Δ2 S hi2 hS
            (hbS _ (hbE _ (hf12.depth ▸ hb))) (huS _ (hf12.usable (huE _ hu)))
        have hg123 := hg12.trans hg3 hx12
        have hx123 := hx12.trans hx3
        have hf123 := hf12.trans hf3
        cases r3 with
        | Err err =>
          dsimp! at h
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg123, hf123, hi3, hx123, fun _ hv => by cases hv⟩
        | Ok level =>
          obtain ⟨l, hl, hatL⟩ := hq3 level rfl
          dsimp! at h
          obtain ⟨positive, hpos, h⟩ := bind_eq_ok h
          split at h
          · rename_i hpositive
            cases Result.ok_injective h
            have hatE := ((hatE.grow hg2.locals).grow hg3.locals).frameGrows (hf2.trans hf3)
            have hatS := ((hatS.restrict huE).grow hg3.locals).frameGrows hf3
            have hatL := hatL.restrict (huS.trans huE)
            exact ⟨G3, Δ3, hg123, hf123, hi3, hx123, fun _ hv d hc ho hp hs =>
              .checkPositive (hatE d hc ho hp hs) (hatS d hc ho hp hs)
                (hatL d hc ho hp hs) (hl.positive hi3.store.universes.storage (hpositive ▸ hpos))⟩
          · obtain ⟨⟨r4, en4⟩, hct, h⟩ := bind_eq_ok h
            have hum3 : (G3.handles.val major).Refines o := by rw [hg123.val_read hm]; exact hum
            obtain ⟨G4, Δ4, hg4, hf4, hi4, hx4, hq4⟩ :=
              (ih.checked_type.exact) en3 major _ hct G3 Δ3 M hi3 (hm.mono hx123)
                (hbm _ (hf123.depth ▸ hb)) (hum3 _ (hf123.usable hu))
            have hg1234 := hg123.trans hg4 hx123
            have hx1234 := hx123.trans hx4
            have hf1234 := hf123.trans hf4
            cases r4 with
            | Err err =>
              dsimp! at h
              cases Result.ok_injective h
              exact ⟨G4, Δ4, hg1234, hf1234, hi4, hx1234, fun _ hv => by cases hv⟩
            | Ok actual =>
              obtain ⟨A, hA, hbA, huA, hatA⟩ := hq4 actual rfl
              dsimp! at h
              obtain ⟨⟨r5, en5⟩, hfamily, h⟩ := bind_eq_ok h
              have hx234 := (hx2.trans hx3).trans hx4
              have hg234 := (hg2.trans hg3 hx2).trans hg4 (hx2.trans hx3)
              have huA4 := huA.trans hum3
              have huE4 : (G4.handles.val expected).Refines o := by rw [hg234.val_read hE]; exact huE
              obtain ⟨G5, Δ5, hg5, hf5, hi5, hx5, hq5⟩ :=
                ih.same_family_instance en4 actual expected _ hfamily G4 Δ4 A E hi4 hA (hE.mono hx234)
                  (hbA _ (hbm _ (hf1234.depth ▸ hb))) (hbE _ (hf1234.depth ▸ hb))
                  (huA4 _ (hf1234.usable hu)) (huE4 _ (hf1234.usable hu))
              have hg12345 := hg1234.trans hg5 hx1234
              have hx12345 := hx1234.trans hx5
              have hf12345 := hf1234.trans hf5
              cases r5 with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨G5, Δ5, hg12345, hf12345, hi5, hx12345, fun _ hv => by cases hv⟩
              | Ok yes =>
                dsimp! at h
                split at h
                · rename_i hyes
                  cases Result.ok_injective h
                  have hatE := ((((hatE.grow hg2.locals).grow hg3.locals).grow hg4.locals).grow hg5.locals).frameGrows
                    (((hf2.trans hf3).trans hf4).trans hf5)
                  have hatS := (((hatS.restrict huE).grow hg3.locals).grow hg4.locals).grow hg5.locals
                  have hatS := hatS.frameGrows ((hf3.trans hf4).trans hf5)
                  have hatL := ((hatL.restrict (huS.trans huE)).grow hg4.locals).grow hg5.locals
                  have hatL := hatL.frameGrows (hf4.trans hf5)
                  have hatA := ((hatA.restrict hum3).grow hg5.locals).frameGrows hf5
                  have hatF := (hq5 yes rfl hyes).restrict (LocalOrigin.Refines.join huA4 huE4)
                  exact ⟨G5, Δ5, hg12345, hf12345, hi5, hx12345, fun _ hv d hc ho hp hs =>
                    .checkFamily (hatE d hc ho hp hs) (hatS d hc ho hp hs) (hatL d hc ho hp hs)
                      (hatA d hc ho hp hs) (hatF d hc ho hp hs)⟩
                · obtain ⟨err, herr, h⟩ := bind_eq_ok h
                  cases Result.ok_injective h
                  exact ⟨G5, Δ5, hg12345, hf12345, hi5, hx12345, fun _ hv => by cases hv⟩

end Kernel.Proof.Nbe
