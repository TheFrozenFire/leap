import Proof.Nbe.EnterFootprintBE
import Proof.Nbe.ManyBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Batched application preserves the local prefix through lambda entry and ordinary applications. -/
theorem apply_many_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_many_loop_footprint W names (Proof.Core.body fs) := by
  intro args self f i out h G Δ a xs o hinv ha has hba hbas huo huf huas n hp hap hxp
  have finish : ∀ (self' : nbe.Engine) f' (next : Usize) G' Δ' a',
      GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' → Inv W G' Δ' names self' →
      EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names self') →
      ReadsVal (Rd.ofEngine names self') f' a' → a'.Below Δ'.depth → (G'.handles.val f').Refines o →
      LocalFootprint n self self' → a'.LocalPrefix W n →
      Proof.Core.apply_many_loop fs args self' f' next = ok out → PrefixPost W names n self out := by
    intro self' f' next G' Δ' a' hg hf hi' hx hr hb hu hfp hpre hcall
    obtain ⟨hfp2, hp2, hpr2⟩ := ih.apply_many_loop_footprint args self' f' next out hcall G' Δ' a' xs o
      hi' hr (readsVals_mono has hx) hb (by rw [hf.depth]; exact hbas) (hf.allows huo) hu
      (readsVals_origins hg has huas) n hi'.prefixes hpre hxp
    exact ⟨hfp.trans hfp2, hp2, hpr2⟩
  dsimp only [Proof.Core.apply_many_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hslot := view_val_slot (names := names) hv hn
    obtain ⟨s, hstep, h⟩ := bind_eq_ok h
    have nonlam : ∀ (r : core.result.Result nbe.V nbe.Failure) self1 arg b,
        Proof.Core.apply fs self f arg = ok (r, self1) → ReadsVal (Rd.ofEngine names self) arg b →
        xs[i.val]? = some b → (G.handles.val arg).Refines o →
        (match r with
        | .Ok val => do let i2 ← i + 1#usize; ok (Sum.inl (self1, val, i2))
        | .Err _ => ok (Sum.inr (r, self1))) = ok s → PrefixPost W names n self out := by
      intro r self1 arg b happ hb hbi hub hs
      have hbb := hbas b (List.mem_of_getElem? hbi)
      obtain ⟨hfp1, hp1, hpr1⟩ := ih.apply_footprint self f arg _ happ G Δ a b hinv ha hb hba hbb
        (huf _ huo) (hub _ huo) n hp hap (hxp b (List.mem_of_getElem? hbi))
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
        ih.apply self f arg _ happ G Δ a b hinv ha hb hba hbb (huf _ huo) (hub _ huo)
      cases r with
      | Err err =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨hfp1, hp1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨next, hnext, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq1 val rfl
        obtain ⟨c', hc', hcp⟩ := hpr1 val rfl
        have heq := Reads.functional hc' hc
        subst c'
        exact finish self1 val next G1 Δ1 c hg1 hf1 hinv1 hx1 hc
          (by rw [hf1.depth]; exact hscc _ ⟨hba, hbb⟩)
          (huc.trans (LocalOrigin.Refines.join huf hub)) hfp1 hcp h
    cases node with
    | Lam d env body =>
      obtain ⟨τ, rfl, hτ⟩ := ha.lam_inv hslot
      obtain ⟨hdp, hτp, hbodyp⟩ := hap
      obtain ⟨hol, hfree⟩ := hinv.handles.lam_parts hslot
      obtain ⟨⟨⟨env1, body1, next⟩, self1⟩, henter, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G1, hg1, hinv1, hx1, τ', hτ', hscτ', huτ', b, hbi, hpath⟩ :=
        enter_lams_spec henter hinv hτ has huo (hol.trans huf) huas
          (fun hf => huf.ne_independent (hfree hf))
      have hτpre : τ'.LocalPrefix W n :=
        hpath.local_prefix (hτp.push (hxp b (List.mem_of_getElem? hbi))) hxp
      have hbody := hpath.scoped (hinv.termScopes.closures f _ hslot (huf _ huo)).2
      have hbτ' := hscτ' _ hba hbas
      have huτ'1 := huτ' _ huo
      obtain ⟨⟨r, self2⟩, heval, hstep⟩ := bind_eq_ok hstep
      obtain ⟨hfp2, hp2, hpr2⟩ := ih.eval_footprint self1 env1 body1 _ heval G1 Δ τ' hinv1 hτ'
        hbτ' huτ'1 hbody n hinv1.prefixes (hpath.scoped hbodyp) hτpre
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
        ih.eval self1 env1 body1 _ heval G1 Δ τ' hinv1 hτ' hbτ' huτ'1 hbody
      have hfp1 : LocalFootprint n self self1 := .of_eq (congrArg (·.contents) (enter_lams_local_ids henter))
      cases r with
      | Err err =>
        cases Result.ok_injective hstep
        cases Result.ok_injective h
        exact ⟨hfp1.trans hfp2, hp2, fun _ h => by cases h⟩
      | Ok val =>
        cases Result.ok_injective hstep
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val rfl
        obtain ⟨c', hc', hcp⟩ := hpr2 val rfl
        have heq := Reads.functional hc' hc
        subst c'
        have hobody : (G1.termOrigin W Δ env1 body1).Refines o :=
          LocalOrigin.Refines.join huτ' (termOrigin_refines huo
            (fun hf => huf.ne_independent (hfree (hpath.free_body hf))))
        exact finish self2 val next G2 Δ2 c (hg1.trans hg2 hx1) hf2 hinv2 (hx1.trans hx2) hc
          (by rw [hf2.depth]; exact hscc _ hbτ') (huc.trans hobody) (hfp1.trans hfp2) hcp h
    | _ =>
      obtain ⟨arg, harg, hstep⟩ := bind_eq_ok hstep
      have hargi : args.val[i.val]? = some arg := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at harg
        split at harg
        · simp at harg
        · rename_i x hx
          cases Result.ok_injective harg
          exact hx
      obtain ⟨b, hbi, hb⟩ := readsVals_index has i.val arg hargi
      obtain ⟨⟨r, self1⟩, happ, hstep⟩ := bind_eq_ok hstep
      exact nonlam r self1 arg b happ hb hbi (huas arg (List.mem_of_getElem? hargi)) hstep
  · cases Result.ok_injective h
    exact ⟨.refl _ _, hp, fun r hr => by cases hr; exact ⟨a, ha, hap⟩⟩

end Kernel.Proof.Nbe
