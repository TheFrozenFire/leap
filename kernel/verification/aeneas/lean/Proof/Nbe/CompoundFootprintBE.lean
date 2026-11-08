import Proof.Nbe.LetFootprintBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Compound evaluation preserves the local prefix through closures, lets, applications and projections. -/
theorem eval_compound_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_compound (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσp
  have hsem := eval_compound_semantics W names fs ih self env e out h G Δ σ hinv henv hb hu hterms
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hn := hinv.world.terms view e node hview hnode
  cases node with
  | App f a => exact ih.eval_app_footprint self env e out h G Δ σ hinv henv hb hu hterms n hp ht hσp
  | Lam d b =>
    obtain ⟨⟨v, self1⟩, hpush, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hi, vals, hvals, rfl⟩ := push_structure hpush
    obtain ⟨G1, Δ1, hg, hf, hinv1, hs, hq⟩ := hsem
    refine ⟨.of_eq rfl, hp.transfer hs rfl rfl, fun w hw => ?_⟩
    cases hw
    refine ⟨.lam d σ b, .lam ?_ (henv.mono hs), ht.sub hn (by simp [nodeChildren]), hσp,
      ht.sub hn (by simp [nodeChildren])⟩
    simp [Rd.slotVal, hvals, hi]
  | Pi d b =>
    obtain ⟨⟨v, self1⟩, hpush, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hi, vals, hvals, rfl⟩ := push_structure hpush
    obtain ⟨G1, Δ1, hg, hf, hinv1, hs, hq⟩ := hsem
    refine ⟨.of_eq rfl, hp.transfer hs rfl rfl, fun w hw => ?_⟩
    cases hw
    refine ⟨.pi d σ b, .pi ?_ (henv.mono hs), ht.sub hn (by simp [nodeChildren]), hσp,
      ht.sub hn (by simp [nodeChildren])⟩
    simp [Rd.slotVal, hvals, hi]
  | Let ty value body =>
    exact ih.eval_let_footprint self env value body out h G Δ σ e ty hinv henv hb hu hterms hn n hp ht hσp
  | Proj decl field s =>
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨hfp1, hp1, hpr1⟩ := ih.eval_footprint self env s _ he G Δ σ hinv henv hb hu
      (hterms.sub hn (by simp [nodeChildren])) n hp (ht.sub hn (by simp [nodeChildren])) hσp
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ := ih.eval self env s _ he G Δ σ hinv henv hb hu
      (hterms.sub hn (by simp [nodeChildren]))
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨hfp1, hp1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
      obtain ⟨ap, hap, happ⟩ := hpr1 val rfl
      have heq := Reads.functional hap ha
      subst ap
      have hua : G1.UsableVal Δ1 val :=
        huse Δ1 (hf1.allows (LocalOrigin.join_allows hu (termOrigin_allows W Δ s)))
      obtain ⟨hfp2, hp2, hpr2⟩ := ih.project_footprint self1 val decl field out h G1 Δ1 a hinv1 ha
        (by rw [hf1.depth]; exact hsc _ hb) hua (hinv1.projName hn) n hp1 happ
      exact ⟨hfp1.trans hfp2, hp2, hpr2⟩
  | _ => simp at h

/-- Compound evaluation supplies both the semantic judgment and its creation footprint. -/
theorem eval_compound_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_compound W names (Proof.Core.body fs) :=
  ⟨eval_compound_semantics W names fs ih, eval_compound_footprint_body W names fs ih⟩

end Kernel.Proof.Nbe
