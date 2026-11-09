import Proof.Nbe.LetLoopFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Lambda argument consumption evaluates only its scoped arguments and residual body. -/
theorem eval_lam_args_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_lam_args_loop_footprint W names (Proof.Core.body fs) := by
  intro args self env i lenv body out h G Δ σ τ hinv hσ hτ hbσ hbτ huσ huτ hi hbody hargs
    n hp hσp hτp hbp hap
  have done : PrefixLamPost W names n self (.Ok (lenv, body, i), self) :=
    ⟨.refl _ _, hp, fun r hr => by cases hr; exact ⟨⟨τ, hτ, hτp⟩, hbp⟩⟩
  dsimp only [Proof.Core.eval_lam_args_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hW := hinv.world.terms view body node hv hn
    cases node with
    | Lam d b =>
      obtain ⟨i1, hsub, h⟩ := bind_eq_ok h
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
      have hmem := List.mem_of_getElem? ht'
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      obtain ⟨hfp1, hp1, hpr1⟩ := ih.eval_footprint self env term _ he G Δ σ hinv hσ hbσ huσ
        (hargs term hmem) n hp (hap term hmem) hσp
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
        ih.eval self env term _ he G Δ σ hinv hσ hbσ huσ (hargs term hmem)
      cases r with
      | Err err => cases Result.ok_injective h; exact ⟨hfp1, hp1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
        obtain ⟨a', ha', hap'⟩ := hpr1 val rfl
        have heq := Reads.functional ha' ha
        subst a'
        have huenv1 : G1.UsableEnv Δ1 env := by
          change (G1.handles.env env).Allows Δ1
          rw [hg1.envOrigin hσ]; exact hf1.allows huσ
        have hulenv1 : G1.UsableEnv Δ1 lenv := by
          change (G1.handles.env lenv).Allows Δ1
          rw [hg1.envOrigin hτ]; exact hf1.allows huτ
        have huval1 : G1.UsableVal Δ1 val :=
          huse Δ1 (hf1.allows (LocalOrigin.join_allows huσ (termOrigin_allows _ _ _)))
        obtain ⟨⟨lenv1, self2⟩, hext, h⟩ := bind_eq_ok h
        obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
          extend_spec names self1 lenv val lenv1 self2 τ a hinv1.store.extended hext (hτ.mono hs1) ha
        obtain ⟨G2, hinv2, hg2, -, -, -, hulenv2, href2⟩ :=
          hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret
            (EnvRep.isSome (hτ.mono hs1)) (Reads.isSome ha) hulenv1 huval1
        have huenv2 : G2.UsableEnv Δ1 env := by
          change (G2.handles.env env).Allows Δ1
          rw [(hg1.trans hg2 hs1).envOrigin hσ]; exact hf1.allows huσ
        obtain ⟨hfp3, hp3, hpr3⟩ := ih.eval_lam_args_loop_footprint args _ env i1 lenv1 b out h
          G2 Δ1 σ (τ.push a) hinv2 (hσ.mono (hs1.toStoreExtends.trans hs2)) hr2
          (by rw [hf1.depth]; exact hbσ) (by rw [hf1.depth]; exact hbτ.push (hsc _ hbσ))
          huenv2 hulenv2 (by omega)
          (by rw [hf1.termLocals]; exact hbody.sub hW (by simp [nodeChildren]))
          (by rw [hf1.termLocals]; exact hargs) n (hp1.transfer hs2 rfl rfl)
          hσp (hτp.push hap') (hbp.sub hW (by simp [nodeChildren])) hap
        exact ⟨fun c j ty value hj => (hfp3 c j ty value hj).trans (hfp1 c j ty value hj), hp3, hpr3⟩
    | _ => cases Result.ok_injective h; exact done
  · cases Result.ok_injective h; exact done

end Kernel.Proof.Nbe
