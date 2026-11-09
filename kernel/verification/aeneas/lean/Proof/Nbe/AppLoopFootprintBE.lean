import Proof.Nbe.LamArgsFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Application spine evaluation preserves the common local prefix of its head and arguments. -/
theorem eval_app_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_app_loop_footprint W names (Proof.Core.body fs) := by
  intro self env e head args f i out h G Δ σ a hinv hσ ha hbσ hba huσ hua hi hargs n hp hσp hap hargsp
  have finish : ∀ (self' : nbe.Engine) f' (next : Usize) G' Δ' a',
      GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' → Inv W G' Δ' names self' →
      StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') →
      ReadsVal (Rd.ofEngine names self') f' a' → a'.Below Δ'.depth → G'.UsableVal Δ' f' →
      LocalFootprint n self self' → a'.LocalPrefix W n → next.val ≤ args.val.length →
      Proof.Core.eval_app_loop fs self' env e head args f' next = ok out →
      PrefixPost W names n self (appLoopResult out) := by
    intro self' f' next G' Δ' a' hg hf hi' hx hr hb hu hfp hpre hnext hcall
    have hue : G'.UsableEnv Δ' env := by
      change (G'.handles.env env).Allows Δ'
      rw [hg.envOrigin hσ]; exact hf.allows huσ
    obtain ⟨hfp2, hp2, hpr2⟩ := ih.eval_app_loop_footprint self' env e head args f' next out hcall
      G' Δ' σ a' hi' (hσ.mono hx) hr (by rw [hf.depth]; exact hbσ) hb hue hu hnext
      (by rw [hf.termLocals]; exact hargs) n hi'.prefixes hσp hpre hargsp
    exact ⟨hfp.trans hfp2, hp2, hpr2⟩
  dsimp only [Proof.Core.eval_app_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨i1, hsub, h⟩ := bind_eq_ok h
    have hminus : i.val = i1.val + 1 := by
      have he := UScalar.sub_equiv i 1#usize
      rw [hsub] at he
      have := he.2.1
      have h1 : (1#usize : Usize).val = 1 := rfl
      omega
    obtain ⟨term, ht, h⟩ := bind_eq_ok h
    have ht' : args.val[i1.val]? = some term := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at ht
      split at ht
      · simp at ht
      · rename_i x hx
        cases Result.ok_injective ht
        exact hx
    have hm := List.mem_of_getElem? ht'
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨hfp1, hp1, hpr1⟩ := ih.eval_footprint self env term _ he G Δ σ hinv hσ hbσ huσ
      (hargs term hm) n hp (hargsp term hm) hσp
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
      ih.eval self env term _ he G Δ σ hinv hσ hbσ huσ (hargs term hm)
    cases r with
    | Err err =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨hfp1, hp1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
      obtain ⟨b', hb', hbp⟩ := hpr1 val rfl
      have heq := Reads.functional hb' hb
      subst b'
      have hub1 : G1.UsableVal Δ1 val :=
        hub Δ1 (hf1.allows (LocalOrigin.join_allows huσ (termOrigin_allows W Δ term)))
      have huf1 : G1.UsableVal Δ1 f := by
        change (G1.handles.val f).Allows Δ1
        rw [hg1.valOrigin ha]; exact hf1.allows hua
      obtain ⟨s, hstep, h⟩ := bind_eq_ok h
      obtain ⟨view, hv, hstep⟩ := bind_eq_ok hstep
      obtain ⟨node, hn, hstep⟩ := bind_eq_ok hstep
      have hslot := view_val_slot (names := names) hv hn
      have ha1 := ha.mono hs1.toStoreExtends
      have nonlam : ∀ (r : core.result.Result nbe.V nbe.Failure) self2,
          Proof.Core.apply fs self1 f val = ok (r, self2) →
          (match r with
          | .Ok val1 => ok (Sum.inr (self2, env, e, head, args, val1, i1))
          | .Err _ => ok (Sum.inl (r, self2))) = ok s →
          PrefixPost W names n self (appLoopResult out) := by
        intro r self2 happ hs
        have hba1 : a.Below Δ1.depth := by rw [hf1.depth]; exact hba
        have hbb1 : b.Below Δ1.depth := by rw [hf1.depth]; exact hscb _ hbσ
        obtain ⟨hfp2, hp2, hpr2⟩ := ih.apply_footprint self1 f val _ happ G1 Δ1 a b hinv1
          ha1 hb hba1 hbb1 huf1 hub1 n hp1 hap hbp
        obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
          ih.apply self1 f val _ happ G1 Δ1 a b hinv1 ha1 hb hba1 hbb1 huf1 hub1
        cases r with
        | Err err =>
          cases Result.ok_injective hs
          cases Result.ok_injective h
          exact ⟨hfp1.trans hfp2, hp2, fun _ h => by cases h⟩
        | Ok val1 =>
          cases Result.ok_injective hs
          obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val1 rfl
          obtain ⟨c', hc', hcp⟩ := hpr2 val1 rfl
          have heq := Reads.functional hc' hc
          subst c'
          exact finish self2 val1 i1 G2 Δ2 c (hg1.trans hg2 hs1) (hf1.trans hf2) hinv2
            (hs1.trans hs2) hc (by rw [hf2.depth]; exact hscc _ ⟨hba1, hbb1⟩)
            (huc _ (hf2.allows (LocalOrigin.join_allows huf1 hub1))) (hfp1.trans hfp2) hcp (by omega) h
      cases node with
      | Lam d lenv body =>
        obtain ⟨τ, rfl, hτ⟩ := ha1.lam_inv hslot
        obtain ⟨hdomp, hτp, hbodyp⟩ := hap
        have hbaτ : τ.Below Δ.depth := hba
        obtain ⟨hol, hfree⟩ := hinv1.handles.lam_parts hslot
        have hul : G1.UsableEnv Δ1 lenv := hol _ huf1
        obtain ⟨⟨lenv1, self2⟩, hext, hstep⟩ := bind_eq_ok hstep
        obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
          extend_spec names self1 lenv val lenv1 self2 τ b hinv1.store.extended hext hτ hb
        obtain ⟨G2, hinv2, hg2, -, -, -, hul2, href2⟩ :=
          hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret hτ.isSome hb.isSome hul hub1
        have huenv2 : G2.UsableEnv Δ1 env := by
          change (G2.handles.env env).Allows Δ1
          rw [(hg1.trans hg2 hs1).envOrigin hσ]; exact hf1.allows huσ
        have hbt : (τ.push b).Below Δ1.depth := by rw [hf1.depth]; exact hbaτ.push (hscb _ hbσ)
        have hbd := (hinv1.termScopes.closures f _ hslot huf1).2
        have hargs1 : ∀ e ∈ args.val, TermScoped W Δ1.termLocals.length e := by rw [hf1.termLocals]; exact hargs
        obtain ⟨⟨rlam, self3⟩, hlam, hstep⟩ := bind_eq_ok hstep
        obtain ⟨hfp3, hp3, hpr3⟩ := ih.eval_lam_args_footprint _ env args i1 lenv1 body _ hlam
          G2 Δ1 σ (τ.push b) hinv2 (hσ.mono (hs1.toStoreExtends.trans hs2)) hr2
          (by rw [hf1.depth]; exact hbσ) hbt huenv2 hul2 (by omega) hbd hargs1
          n (hp1.transfer hs2 rfl rfl) hσp (hτp.push hbp) hbodyp hargsp
        obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
          ih.eval_lam_args _ env args i1 lenv1 body _ hlam G2 Δ1 σ (τ.push b) hinv2
            (hσ.mono (hs1.toStoreExtends.trans hs2)) hr2 (by rw [hf1.depth]; exact hbσ)
            hbt huenv2 hul2 (by omega) hbd hargs1
        have hp03 : LocalFootprint n self self3 :=
          fun c j ty value hj => (hfp3 c j ty value hj).trans (hfp1 c j ty value hj)
        cases rlam with
        | Err err =>
          obtain ⟨s1, hs1', hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hs1'
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨hp03, hp3, fun _ h => by cases h⟩
        | Ok result =>
          obtain ⟨lenv2, body1, next⟩ := result
          obtain ⟨τ', hτ', hscτ', huτ', hpath⟩ := hq3 _ rfl
          obtain ⟨⟨τp, hτp', hτpp⟩, hbody1p⟩ := hpr3 _ rfl
          have heq := Reads.functional hτp' hτ'
          subst τp
          have holam := lamArgsOrigin_allows (W := W) (args := args.val) (body := body) huenv2 hul2
          have hlallow := hf3.allows holam
          have hpath1 := hpath.here hinv3.current hlallow
          have hbτ' : τ'.Below Δ3.depth := by rw [hf3.depth]; exact hscτ' _ (by rw [hf1.depth]; exact hbσ) hbt
          have huτ'1 := huτ' _ hlallow
          have hbody1 : TermScoped W Δ3.termLocals.length body1 := by
            rw [hf3.termLocals]; exact hpath1.scoped hbd
          obtain ⟨s1, hinner, hstep⟩ := bind_eq_ok hstep
          obtain ⟨⟨reval, self4⟩, heval, hinner⟩ := bind_eq_ok hinner
          obtain ⟨hfp4, hp4, hpr4⟩ := ih.eval_footprint self3 lenv2 body1 _ heval G3 Δ3 τ'
            hinv3 hτ' hbτ' huτ'1 hbody1 n hp3 hbody1p hτpp
          obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, hq4⟩ :=
            ih.eval self3 lenv2 body1 _ heval G3 Δ3 τ' hinv3 hτ' hbτ' huτ'1 hbody1
          cases reval with
          | Err err =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            cases Result.ok_injective h
            exact ⟨hp03.trans hfp4, hp4, fun _ h => by cases h⟩
          | Ok val2 =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            obtain ⟨c, hc, hscc, huc, hatc⟩ := hq4 val2 rfl
            obtain ⟨c', hc', hcp⟩ := hpr4 val2 rfl
            have heq := Reads.functional hc' hc
            subst c'
            exact finish self4 val2 next G4 Δ4 c
              (hg1.trans (hg2.trans (hg3.trans hg4 hs3) hs2) hs1) (hf1.trans (hf3.trans hf4)) hinv4
              (hs1.toStoreExtends.trans (hs2.trans (hs3.trans hs4).toStoreExtends)) hc (by rw [hf4.depth]; exact hscc _ hbτ')
              (huc _ (hf4.allows (LocalOrigin.join_allows huτ'1 (termOrigin_allows W Δ3 body1))))
              (hp03.trans hfp4) hcp (by have hh : next.val ≤ i1.val := hpath1.remaining_le; omega) h
      | _ =>
        obtain ⟨⟨r, self2⟩, happ, hstep⟩ := bind_eq_ok hstep
        exact nonlam r self2 happ hstep
  · cases Result.ok_injective h
    exact ⟨.refl _ _, hp, fun v hv => by cases hv; exact ⟨a, ha, hap⟩⟩

end Kernel.Proof.Nbe
