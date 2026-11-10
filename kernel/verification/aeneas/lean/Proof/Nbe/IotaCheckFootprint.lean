import Proof.Nbe.IotaChoiceFootprint
import Proof.Nbe.MajorFootprint
import Proof.Nbe.ReductionIotaCheck

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The family gate derives the exact K, positive-universe, or checked-family rule. -/
theorem iotaCheckChoice_footprint {W names fs} (ih : CoreSpec W names fs)
    (majorFoot : MajorFootprintContract W names fs)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (sortFoot : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (family : Scalar2FootprintContract W names (Proof.Core.same_family_instance fs))
    {self k n levels args major_index major choice}
    (h : iotaCheckChoice fs self k n levels args major_index major = ok choice)
    {G Δ us codes M key o} (hi : Inv W G Δ names self)
    (hls : (Rd.ofEngine names self).LvlsReads levels us)
    (ha : ArgsIn (Rd.ofEngine names self) G key o args.data.val codes)
    (hm : ReadsVal (Rd.ofEngine names self) major M) (hbm : ScopedBy key M)
    (hum : (G.handles.val major).Refines o) (hb : key Δ.depth) (hu : o.Allows Δ) {bound}
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : M.LocalPrefix W bound)
    (argsWithin : ∀ a ∈ codes, a.LocalPrefix W bound) :
    LocalFootprint bound self (match choice with | .inl en => en | .inr p => p.2) ∧
      StorePrefixInv W (Rd.ofEngine names (match choice with | .inl en => en | .inr p => p.2)) := by
  unfold iotaCheckChoice at h
  cases k with
  | true =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes⟩
  | false =>
    dsimp! at h
    obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
    obtain ⟨hprebound, hpreeq⟩ := smallvec_prefix hpre
    obtain ⟨⟨r1, en1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ :=
      ih.major_premise self n levels pre _ he G Δ us (codes.take major_index.val) key o
        hi hls hb hu (by rw [hpreeq]; exact List.forall₂_take _ ha)
    obtain ⟨foot1, prefixes1, bounded1⟩ := majorFoot self n levels pre _ he G Δ us (codes.take major_index.val) key o
      hi hls hb hu (by rw [hpreeq]; exact List.forall₂_take _ ha) bound prefixes
      (fun a ha => argsWithin a (List.mem_of_mem_take ha))
    cases r1 with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1⟩
    | Ok expected =>
      obtain ⟨E, hE, hbE, huE, hatE⟩ := hq1 expected rfl
      obtain ⟨E', hE', withinE⟩ := bounded1 expected rfl
      cases Reads.functional hE' hE
      dsimp! at h
      obtain ⟨⟨r2, en2⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ :=
        (ih.value_type.exact) en1 expected _ hvt G1 Δ1 E hi1 hE (hbE _ (hf1.depth ▸ hb))
          (huE _ (hf1.usable hu))
      obtain ⟨foot2, prefixes2, bounded2⟩ := valueType en1 expected _ hvt G1 Δ1 E hi1 hE
        (hbE _ (hf1.depth ▸ hb)) (huE _ (hf1.usable hu)) bound prefixes1 withinE
      have foot12 := foot1.trans foot2
      have hg12 := hg1.trans hg2 hx1
      have hx12 := hx1.trans hx2
      have hf12 := hf1.trans hf2
      cases r2 with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨foot12, prefixes2⟩
      | Ok sort =>
        obtain ⟨S, hS, hbS, huS, hatS⟩ := hq2 sort rfl
        obtain ⟨S', hS', withinS⟩ := bounded2 sort rfl
        cases Reads.functional hS' hS
        dsimp! at h
        obtain ⟨⟨r3, en3⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩ :=
          ih.sort_level en2 sort _ hsort G2 Δ2 S hi2 hS
            (hbS _ (hbE _ (hf12.depth ▸ hb))) (huS _ (hf12.usable (huE _ hu)))
        obtain ⟨foot3, prefixes3⟩ := sortFoot en2 sort _ hsort G2 Δ2 S hi2 hS
          (hbS _ (hbE _ (hf12.depth ▸ hb))) (huS _ (hf12.usable (huE _ hu))) bound prefixes2 withinS
        have foot123 := foot12.trans foot3
        have hg123 := hg12.trans hg3 hx12
        have hx123 := hx12.trans hx3
        have hf123 := hf12.trans hf3
        cases r3 with
        | Err err =>
          dsimp! at h
          cases Result.ok_injective h
          exact ⟨foot123, prefixes3⟩
        | Ok level =>
          obtain ⟨l, hl, hatL⟩ := hq3 level rfl
          dsimp! at h
          obtain ⟨positive, hpos, h⟩ := bind_eq_ok h
          split at h
          · rename_i hpositive
            cases Result.ok_injective h
            exact ⟨foot123, prefixes3⟩
          · obtain ⟨⟨r4, en4⟩, hct, h⟩ := bind_eq_ok h
            have hum3 : (G3.handles.val major).Refines o := by rw [hg123.val_read hm]; exact hum
            obtain ⟨G4, Δ4, hg4, hf4, hi4, hx4, hq4⟩ :=
              (ih.checked_type.exact) en3 major _ hct G3 Δ3 M hi3 (hm.mono hx123)
                (hbm _ (hf123.depth ▸ hb)) (hum3 _ (hf123.usable hu))
            obtain ⟨foot4, prefixes4, bounded4⟩ := checked en3 major _ hct G3 Δ3 M hi3 (hm.mono hx123)
              (hbm _ (hf123.depth ▸ hb)) (hum3 _ (hf123.usable hu)) bound prefixes3 within
            have foot1234 := foot123.trans foot4
            have hg1234 := hg123.trans hg4 hx123
            have hx1234 := hx123.trans hx4
            have hf1234 := hf123.trans hf4
            cases r4 with
            | Err err =>
              dsimp! at h
              cases Result.ok_injective h
              exact ⟨foot1234, prefixes4⟩
            | Ok actual =>
              obtain ⟨A, hA, hbA, huA, hatA⟩ := hq4 actual rfl
              obtain ⟨A', hA', withinA⟩ := bounded4 actual rfl
              cases Reads.functional hA' hA
              dsimp! at h
              obtain ⟨⟨r5, en5⟩, hfamily, h⟩ := bind_eq_ok h
              have hx234 := (hx2.trans hx3).trans hx4
              have hg234 := (hg2.trans hg3 hx2).trans hg4 (hx2.trans hx3)
              have huA4 := huA.trans hum3
              have huE4 : (G4.handles.val expected).Refines o := by rw [hg234.val_read hE]; exact huE
              obtain ⟨foot5, prefixes5⟩ :=
                family en4 actual expected _ hfamily G4 Δ4 A E hi4 hA (hE.mono hx234)
                  (hbA _ (hbm _ (hf1234.depth ▸ hb))) (hbE _ (hf1234.depth ▸ hb))
                  (huA4 _ (hf1234.usable hu)) (huE4 _ (hf1234.usable hu))
                  bound prefixes4 withinA withinE
              cases r5 with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨foot1234.trans foot5, prefixes5⟩
              | Ok yes =>
                dsimp! at h
                split at h
                · cases Result.ok_injective h
                  exact ⟨foot1234.trans foot5, prefixes5⟩
                · obtain ⟨err, herr, h⟩ := bind_eq_ok h
                  cases Result.ok_injective h
                  exact ⟨foot1234.trans foot5, prefixes5⟩

end Kernel.Proof.Nbe
