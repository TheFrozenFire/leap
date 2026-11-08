import Proof.Nbe.FootprintBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Let evaluation keeps both the binding and its extended environment in the input prefix. -/
theorem eval_let_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_let_loop_footprint W names (Proof.Core.body fs) := by
  intro value self env body out h G Δ σ e ty hinv henv hb hu hterms hn n hp ht hσp
  dsimp only [Proof.Core.eval_let_loop, Proof.Core.body] at h
  obtain ⟨⟨r, self1⟩, hv, h⟩ := bind_eq_ok h
  have hchild : value ∈ nodeChildren (.Let ty value body) := by simp [nodeChildren]
  obtain ⟨hfp1, hp1, hpr1⟩ := ih.eval_footprint self env value _ hv G Δ σ hinv henv hb hu
    (hterms.sub hn hchild) n hp (ht.sub hn hchild) hσp
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ := ih.eval self env value _ hv G Δ σ hinv henv hb hu
    (hterms.sub hn hchild)
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨hfp1, hp1, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
    obtain ⟨ap, hap, happ⟩ := hpr1 val rfl
    have hapEq := Reads.functional hap ha
    subst ap
    have hue1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [hg1.envOrigin henv]
      exact hf1.allows hu
    have hua1 : G1.UsableVal Δ1 val :=
      huse Δ1 (hf1.allows (LocalOrigin.join_allows hu (termOrigin_allows W Δ value)))
    obtain ⟨⟨env2, self2⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
      extend_spec names self1 env val env2 self2 σ a hinv1.store.extended hext (henv.mono hs1) ha
    obtain ⟨G2, hinv2, hg2, -, -, -, hue2, href2⟩ :=
      hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret (EnvRep.isSome (henv.mono hs1))
        (Reads.isSome ha) hue1 hua1
    have hp2 := hp1.transfer hs2 rfl rfl
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    have hW := hinv2.world.terms view body node hview hnode
    have hb2 : (σ.push a).Below Δ1.depth := by
      rw [hf1.depth]
      exact hb.push (hsc Δ.depth hb)
    have hpost : PrefixPost W names n
        { self1 with s := { self1.s with envs := envs, extended := ext } } out := by
      split at h
      · exact ih.eval_let_loop_footprint _ _ _ _ out h G2 Δ1 (σ.push a) body _ hinv2 hr2 hb2 hue2
          (by rw [hf1.termLocals]; exact hterms.sub hn (by simp [nodeChildren])) hW
          n hp2 (ht.sub hn (by simp [nodeChildren])) (hσp.push happ)
      all_goals
        exact ih.eval_footprint _ _ _ out h G2 Δ1 (σ.push a) hinv2 hr2 hb2 hue2
          (by rw [hf1.termLocals]; exact hterms.sub hn (by simp [nodeChildren]))
          n hp2 (ht.sub hn (by simp [nodeChildren])) (hσp.push happ)
    exact ⟨hfp1.trans ((LocalFootprint.of_eq rfl).trans hpost.1), hpost.2⟩

end Kernel.Proof.Nbe
