import Proof.Nbe.Evaluation
import Proof.Nbe.PeelBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The application entry point evaluates the peeled head and its complete spine. -/
theorem eval_app_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_app (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv hσ hbσ huσ hterms
  dsimp only [Proof.Core.eval_app, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨head, args⟩, buf, spill⟩, hp, h⟩ := bind_eq_ok h
  have hpeel : Peeled W e args.val head :=
    peel_apps_spec (fun e n hn => hinv.world.terms view e n hv hn) rfl hp
  let o := G.termOrigin W Δ env e
  have huo : o.Allows Δ := LocalOrigin.join_allows huσ (termOrigin_allows _ _ _)
  have hohead : (G.termOrigin W Δ env head).Refines o :=
    LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
      (termOrigin_refines huo (fun hf => Ghost.termOrigin_ne_independent (hpeel.free.1 hf)))
  obtain ⟨⟨r, self1⟩, heval, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.eval self env head _ heval G Δ σ hinv hσ hbσ huσ (hpeel.scoped hterms).1
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨a, ha, hsca, hua, hata⟩ := hq1 val rfl
    obtain ⟨s, hloop, h⟩ := bind_eq_ok h
    have hout : out = appLoopResult s := by
      cases s <;> exact (Result.ok_injective h).symm
    rw [hout]
    have huenv1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [hg1.envOrigin hσ]
      exact hf1.allows huσ
    have huval1 : G1.UsableVal Δ1 val := hua _ (hf1.allows (hohead _ huo))
    have hol : (appOrigin G1 W Δ1 env val args.val).Refines o := by
      apply LocalOrigin.Refines.join
      · rw [hg1.envOrigin hσ]; exact LocalOrigin.Refines.join_left _ _
      · apply LocalOrigin.Refines.join (hua.trans hohead)
        apply termsOrigin_refines (hf1.allows huo)
        intro term hm hfree
        exact Ghost.termOrigin_ne_independent (hpeel.free.2 term hm hfree)
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
      ih.eval_app_loop self1 env e head args val (Slice.len args) s hloop G1 Δ1 σ a hinv1
        (hσ.mono hs1) ha (by rw [hf1.depth]; exact hbσ)
        (by rw [hf1.depth]; exact hsca _ hbσ) huenv1 huval1 (by simp [Slice.len])
        (by rw [hf1.termLocals]; exact (hpeel.scoped hterms).2)
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, fun v hv => ?_⟩
    obtain ⟨b, hb, hscb, hub, hatb⟩ := hq2 v hv
    refine ⟨b, hb, fun k hk => hscb k ⟨hk, hsca k hk⟩, hub.trans hol, ?_⟩
    have hhead := (hata.restrict hohead).grow hg2.locals
    intro Δ'' hc ho hparams hscope
    apply hpeel.eval
      (hhead Δ'' hc ho (hparams.trans hf2.extends_.params) (hscope.trans hf2.scope))
    exact (hatb.restrict hol) Δ'' hc ho hparams hscope

end Kernel.Proof.Nbe
