import Proof.Nbe.ReductionFamily
import Proof.Nbe.ReductionStep
import Proof.Nbe.LevelListEquality

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The same-family body checks equal heads, universes and every argument. -/
theorem same_family_instance_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.same_family_instance W names (Proof.Core.body fs) := by
  intro self actual expected out h G Δ A E hinv hA hE hbA hbE huA huE
  have hoA := LocalOrigin.Refines.join_left (G.handles.val actual) (G.handles.val expected)
  have hoE := LocalOrigin.Refines.join_right huA huE
  have ho := LocalOrigin.join_allows huA huE
  dsimp only [Proof.Core.same_family_instance, Proof.Core.body] at h
  obtain ⟨⟨ra, en1⟩, hwa, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.whnf self actual _ hwa G Δ A hinv hA hbA huA
  cases ra with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok a =>
    obtain ⟨CA, hrA, hscA, husA, hatA⟩ := hq1 a rfl
    dsimp! at h
    obtain ⟨⟨re, en2⟩, hwe, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.whnf en1 expected _ hwe G1 Δ1 E hinv1 (hE.mono hx1)
        (by rw [hfg1.depth]; exact hbE) (by unfold Ghost.UsableVal; rw [hg1.val_read hE]; exact hfg1.usable huE)
    have hg12 := hg1.trans hg2 hx1
    have hfg12 := hfg1.trans hfg2
    have hx12 := hx1.trans hx2
    cases re with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun _ hv => by cases hv⟩
    | Ok e =>
      obtain ⟨CE, hrE, hscE, husE, hatE⟩ := hq2 e rfl
      dsimp! at h
      obtain ⟨xA, hslotA⟩ := Option.isSome_iff_exists.mp hrA.isSome
      obtain ⟨xE, hslotE⟩ := Option.isSome_iff_exists.mp hrE.isSome
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨viewA, hva, hvA⟩ := engine_view_val (hx2.vals a _ hslotA)
      cases Result.ok_injective hva
      obtain ⟨viewE, hve, hvE⟩ := engine_view_val hslotE
      cases Result.ok_injective hve
      simp only [hvA, hvE, bind_ok] at h
      cases hxA : xA <;> try simp only [hxA] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
      rename_i headA asp
      cases hxE : xE <;> try simp only [hxE] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
      rename_i headE esp
      cases hhA : headA <;> try simp only [hhA] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
      rename_i an al ac
      cases hhE : headE <;> try simp only [hhE] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
      rename_i en el ec
      have hsa : (Rd.ofEngine names en1).slotVal a = some (.Neutral (.Const an al ac) asp) := by
        rw [hslotA, hxA, hhA]
      have hse : (Rd.ofEngine names en2).slotVal e = some (.Neutral (.Const en el ec) esp) := by
        rw [hslotE, hxE, hhE]
      obtain ⟨_, aes, heqa, hha, hspa⟩ := reads_neutral hsa hrA
      obtain rfl := heqa
      obtain ⟨_, ees, heqe, hhe, hspe⟩ := reads_neutral hse hrE
      obtain rfl := heqe
      cases hha with
      | const hnm hla =>
        cases hhe with
        | const hnm hle =>
          split at h
          · cases Result.ok_injective h
            exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
          · rename_i hname
            have hname : an = en := UScalar.eq_of_val_eq (by simpa using hname)
            subst en
            obtain ⟨ba, hpa, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
            · obtain ⟨be, hpe, h⟩ := bind_eq_ok h
              split at h
              · cases Result.ok_injective h
                exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
              · obtain ⟨la, hlenA, h⟩ := bind_eq_ok h
                obtain ⟨le, hlenE, h⟩ := bind_eq_ok h
                have hlaLen := spine_len_spec hinv2.store.spines (hspa.mono hx2.toStoreExtends) hlenA
                have hleLen := spine_len_spec hinv2.store.spines hspe hlenE
                split at h
                · cases Result.ok_injective h
                  exact ⟨G2, Δ2, hg12, hfg12, hinv2, hx12, fun v hv ht => by cases hv; cases ht⟩
                · rename_i hlen
                  have hlen : la = le := UScalar.eq_of_val_eq (by simpa using hlen)
                  obtain ⟨⟨ble, en3⟩, hlv, h⟩ := bind_eq_ok h
                  obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                    NeedsBR.levelsEq_spec W names en2 al el _ hlv G2 Δ2 _ _ hinv2 (hx2.lvls hla) hle
                  dsimp! at h
                  split at h
                  · rename_i htrue
                    have hus := hq3 ble rfl htrue
                    cases hus
                    obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
                    cases Result.ok_injective hv3
                    obtain ⟨aa, haa, h⟩ := bind_eq_ok h
                    obtain ⟨ea, hea, h⟩ := bind_eq_ok h
                    have hsoa : (G3.handles.spine asp).Refines (G.pairOrigin actual expected) := by
                      apply ((hinv3.handles.slotVal ((hx2.trans hx3).vals a _ hsa)).2.1).trans
                      rw [hg3.val_read (hrA.mono hx2), hg2.val_read hrA]
                      exact husA.trans hoA
                    obtain ⟨codesA, hesA, hargsA⟩ := args_in_spec (key := fun k => A.Below k ∧ E.Below k) hinv3.handles
                      (hspa.mono (hx2.trans hx3)) hsoa (fun k hk => (hscA k hk.1).2) haa
                    have hsoe : (G3.handles.spine esp).Refines (G.pairOrigin actual expected) := by
                      apply ((hinv3.handles.slotVal (hx3.vals e _ hse)).2.1).trans
                      rw [hg3.val_read hrE]
                      apply husE.trans
                      rw [hg1.val_read hE]
                      exact hoE
                    obtain ⟨codesE, hesE, hargsE⟩ := args_in_spec (key := fun k => A.Below k ∧ E.Below k) hinv3.handles (hspe.mono hx3)
                      hsoe (fun k hk => (hscE k hk.2).2) hea
                    simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
                      core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
                      core.iter.traits.iterator.Iterator.zip.default,
                      core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
                    obtain ⟨tail, htail, h⟩ := bind_eq_ok h
                    have hcodeslen : codesA.length = codesE.length := by
                      have haLen : aes.length = codesA.length := by rw [hesA]; simp [appElims]
                      have heLen : ees.length = codesE.length := by rw [hesE]; simp [appElims]
                      have := congrArg UScalar.val hlen
                      omega
                    obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
                      ih.same_family_instance_loop _ en3 actual expected a e an al asp an el esp aa ea
                        aa.data.slice ea.data.slice en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                        en3.nodes en3.meta en3.env tail htail G3 Δ3 codesA codesE
                        (fun k => A.Below k ∧ E.Below k) (G.pairOrigin actual expected) hinv3
                        (by rw [hfg3.depth, hfg12.depth]; exact ⟨hbA, hbE⟩)
                        (hfg3.usable (hfg12.usable ho)) hargsA hargsE hcodeslen
                    have hatA' := (((hatA.restrict hoA).grow hg2.locals).grow hg3.locals).grow hg4.locals
                    have hatE' := ((hatE.restrict (by rw [hg1.val_read hE]; exact hoE)).grow hg3.locals).grow hg4.locals
                    cases tail <;> dsimp! at h <;> cases Result.ok_injective h
                    all_goals
                      refine ⟨G4, Δ4, (hg12.trans hg3 hx12).trans hg4 (hx12.trans hx3),
                        (hfg12.trans hfg3).trans hfg4, hinv4, (hx12.trans hx3).trans hx4,
                        fun b hv ht d hc ho hp hs => ?_⟩
                      exact .sameFamily
                        (hatA' d hc ho (hp.trans ((hfg2.trans hfg3).trans hfg4).extends_.params)
                          (hs.trans ((hfg2.trans hfg3).trans hfg4).scope))
                        (hatE' d hc ho (hp.trans (hfg3.trans hfg4).extends_.params)
                          (hs.trans (hfg3.trans hfg4).scope))
                        (hesA ▸ appArgs_appElims codesA) (hesE ▸ appArgs_appElims codesE) hcodeslen
                        (hq4 b hv ht d hc ho hp hs)
                  · cases Result.ok_injective h
                    exact ⟨G3, Δ3, hg12.trans hg3 hx12, hfg12.trans hfg3, hinv3, hx12.trans hx3,
                      fun v hv ht => by cases hv; contradiction⟩

end Kernel.Proof.Nbe
