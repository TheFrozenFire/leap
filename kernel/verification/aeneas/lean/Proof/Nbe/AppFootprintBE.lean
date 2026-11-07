import Proof.Nbe.AppLoopFootprintBE
import Proof.Nbe.ApplicationBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Peeled application evaluation preserves its source term's local prefix. -/
theorem eval_app_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_app (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv hσ hbσ huσ hterms n hp ht hσp
  dsimp only [Proof.Core.eval_app, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨head, args⟩, buf, spill⟩, hpcall, h⟩ := bind_eq_ok h
  have hpeel : Peeled W e args.val head :=
    peel_apps_spec (fun e n hn => hinv.world.terms view e n hv hn) rfl hpcall
  obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨hfp1, hp1, hpr1⟩ := ih.eval_footprint self env head _ he G Δ σ hinv hσ hbσ huσ
    (hpeel.scoped hterms).1 n hp (hpeel.scoped ht).1 hσp
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.eval self env head _ he G Δ σ hinv hσ hbσ huσ (hpeel.scoped hterms).1
  cases r with
  | Err err => cases Result.ok_injective h; exact ⟨hfp1, hp1, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨a, ha, hsca, hua, hata⟩ := hq1 val rfl
    obtain ⟨a', ha', hap⟩ := hpr1 val rfl
    have heq := Reads.functional ha' ha
    subst a'
    obtain ⟨s, hloop, h⟩ := bind_eq_ok h
    have hout : out = appLoopResult s := by cases s <;> exact (Result.ok_injective h).symm
    rw [hout]
    have huenv1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [hg1.envOrigin hσ]; exact hf1.allows huσ
    obtain ⟨hfp2, hp2, hpr2⟩ := ih.eval_app_loop_footprint self1 env e head args val (Slice.len args) s hloop
      G1 Δ1 σ a hinv1 (hσ.mono hs1) ha (by rw [hf1.depth]; exact hbσ)
      (by rw [hf1.depth]; exact hsca _ hbσ) huenv1
      (hua _ (hf1.allows (LocalOrigin.join_allows huσ (termOrigin_allows W Δ head))))
      (by simp [Slice.len]) (by rw [hf1.termLocals]; exact (hpeel.scoped hterms).2)
      n hp1 hσp hap (hpeel.scoped ht).2
    exact ⟨hfp1.trans hfp2, hp2, hpr2⟩

/-- Application evaluation supplies both semantic evidence and its footprint. -/
theorem eval_app_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_app W names (Proof.Core.body fs) :=
  ⟨eval_app_semantics W names fs ih, eval_app_footprint_body W names fs ih⟩

end Kernel.Proof.Nbe
