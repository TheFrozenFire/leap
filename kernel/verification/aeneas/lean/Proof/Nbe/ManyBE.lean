import Proof.Nbe.EnterBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Batched value application follows ordinary elimination derivations, including lambda batches. -/
theorem apply_many_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_many_loop W names (Proof.Core.body fs) := by
  intro args self f i out h G Δ a xs o hinv ha has hba hbas huo huf huas
  have finish : ∀ (self' : nbe.Engine) f' (next : Usize) G' Δ' a',
      GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names self' →
      EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names self') →
      ReadsVal (Rd.ofEngine names self') f' a' →
      ScopedBy (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) a' →
      (G'.handles.val f').Refines o →
      AtOrigin G' o Δ' (fun Δ'' => ValuesPrefix W Δ'' xs i.val a next.val a') →
      Proof.Core.apply_many_loop fs args self' f' next = ok out →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims (xs.drop i.val)) r)) Δ' G') := by
    intro self' f' next G' Δ' a' hg hf hinv' hx hr hsc huse hprefix hcall
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
      ih.apply_many_loop args self' f' next out hcall G' Δ' a' xs o hinv' hr
        (readsVals_mono has hx) (by rw [hf.depth]; exact hsc _ ⟨hba, hbas⟩)
        (by rw [hf.depth]; exact hbas) (hf.allows huo) huse (readsVals_origins hg has huas)
    refine ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hinv2, hx.trans hx2, fun r hrr => ?_⟩
    obtain ⟨b, hread, hsc2, huse2, hat2⟩ := hq2 r hrr
    refine ⟨b, hread, fun k hk => hsc2 k ⟨hsc k hk, hk.2⟩, huse2, ?_⟩
    have hp := ValuesPrefix.atOrigin_grow hg2.locals hprefix
    intro Δ'' hc ho hp' hs
    exact (hp Δ'' hc ho (hp'.trans hf2.extends_.params) (hs.trans hf2.scope)).finish
      (hat2 Δ'' hc ho hp' hs)
  dsimp only [Proof.Core.apply_many_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hslot := view_val_slot (names := names) hv hn
    obtain ⟨s, hstep, h⟩ := bind_eq_ok h
    have nonlam : ∀ (r : core.result.Result nbe.V nbe.Failure) self1 arg b,
        Proof.Core.apply fs self f arg = ok (r, self1) →
        ReadsVal (Rd.ofEngine names self) arg b → xs[i.val]? = some b →
        (G.handles.val arg).Refines o →
        (match r with
        | .Ok val => do
          let i2 ← i + 1#usize
          ok (Sum.inl (self1, val, i2))
        | .Err _ => ok (Sum.inr (r, self1))) = ok s →
        EnginePost W names G Δ self out
          (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
            (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims (xs.drop i.val)) r)) Δ' G') := by
      intro r self1 arg b happ hb hbi hub hs
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
        ih.apply self f arg _ happ G Δ a b hinv ha hb hba
          (hbas b (List.mem_of_getElem? hbi)) (huf _ huo) (hub _ huo)
      have hop : (G.pairOrigin f arg).Refines o := LocalOrigin.Refines.join huf hub
      cases r with
      | Err err =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨next, hnext, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hnext' : next.val = i.val + 1 := by
          have ht := UScalar.add_equiv i 1#usize
          rw [hnext] at ht
          exact ht.2.1
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq1 val rfl
        apply finish self1 val next G1 Δ1 c hg1 hf1 hinv1 hx1 hc
          (fun k hk => hscc k ⟨hk.1, hk.2 b (List.mem_of_getElem? hbi)⟩)
          (huc.trans hop) ?_ h
        intro Δ'' hcur ho hp hs
        rw [hnext']
        exact .next hbi ((hatc.restrict hop) Δ'' hcur ho hp hs) .done
    cases node with
    | Lam d env body =>
      obtain ⟨τ, rfl, hτ⟩ := ha.lam_inv hslot
      obtain ⟨hol, hfree⟩ := hinv.handles.lam_parts hslot
      obtain ⟨⟨⟨env1, body1, next⟩, self1⟩, henter, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G1, hg1, hinv1, hx1, τ', hτ', hscτ', huτ', b, hbi, hpath⟩ :=
        enter_lams_spec henter hinv hτ has huo (hol.trans huf) huas
          (fun hf => huf.ne_independent (hfree hf))
      have hobody : (G1.termOrigin W Δ env1 body1).Refines o :=
        LocalOrigin.Refines.join huτ' (termOrigin_refines huo
          (fun hf => huf.ne_independent (hfree (hpath.free_body hf))))
      obtain ⟨⟨r, self2⟩, heval, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
        ih.eval self1 env1 body1 _ heval G1 Δ τ' hinv1 hτ'
          (hscτ' _ hba hbas) (huτ' _ huo)
          (hpath.scoped (hinv.termScopes.closures f _ hslot (huf _ huo)).2)
      cases r with
      | Err err =>
        cases Result.ok_injective hstep
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf2, hinv2, hx1.trans hx2, fun _ h => by cases h⟩
      | Ok val =>
        cases Result.ok_injective hstep
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val rfl
        apply finish self2 val next G2 Δ2 c (hg1.trans hg2 hx1) hf2 hinv2 (hx1.trans hx2) hc
          (fun k hk => hscc k (hscτ' k hk.1 hk.2)) (huc.trans hobody) ?_ h
        intro Δ'' hcur ho hp hs
        obtain ⟨v, hv, hprefix⟩ := hpath.prefix ((hatc.restrict hobody) Δ'' hcur ho hp hs)
        exact .next hbi (.beta hv) hprefix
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
    have hge : xs.length ≤ i.val := by
      rename_i hge
      have hlen := has.length_eq
      have hlen' : (Slice.len args).val = args.val.length := by simp [Slice.len]
      simp only [UScalar.lt_equiv] at hge
      rw [hlen'] at hge
      omega
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun r hr => ?_⟩
    cases hr
    exact ⟨a, ha, fun _ hk => hk.1, huf, fun _ _ _ _ _ => by
      simpa [List.drop_eq_nil_iff.mpr hge, appElims] using (Derives.elimsNil (W := W) (f := a))⟩

/-- Applying a value argument slice starts the proved loop at its first argument. -/
theorem apply_many_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_many W names (Proof.Core.body fs) := by
  intro self f args out h G Δ a xs o hinv ha has hba hbas huo huf huas
  exact ih.apply_many_loop args self f 0#usize out h G Δ a xs o hinv ha has hba hbas huo huf huas

end Kernel.Proof.Nbe
