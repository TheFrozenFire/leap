import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Forcing a lambda's body type performs full inference in its captured
 environment extended by the supplied argument, at the pair's origin. -/
theorem body_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.body_type W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hcp hca hup hua
  dsimp only [Proof.Core.body_type, Proof.Core.body] at h
  have hsv : ∃ x, Rd.slotVal (Rd.ofEngine names self) p = some x := by
    cases hp <;> exact ⟨_, by assumption⟩
  obtain ⟨x, hx⟩ := hsv
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  simp only [hv1, hv2, bind_ok] at h
  cases hp with
  | @lam _ d envId b σ hv henv =>
    have hsl := Option.some.inj (hx.symm.trans hv)
    subst x
    obtain ⟨slot, hs, hslot⟩ := Option.map_eq_some_iff.mp hv
    have hso := hinv.handles.slots p slot hs
    rw [hslot] at hso
    obtain ⟨-, hco, hfree⟩ := hso
    obtain ⟨⟨env2, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
      extend_spec names self envId a env2 self1 σ ca hinv.store.extended he henv ha
    obtain ⟨G1, hinv1, hg1, -, -, -, huse1, href1⟩ :=
      hinv.extend hs1 hok1 hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) (hco Δ hup) hua
    obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
      ih.infer _ true env2 b out h G1 Δ (σ.push ca) hinv1 hr1 (hcp.push hca) huse1
    refine ⟨G', Δ', hg1.trans hg hs1, hfg, hinv', hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hu, hat⟩ := hq t ht
    have hpair : ((G.handles.env envId).join (G.handles.val a)).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (hco.trans (LocalOrigin.Refines.join_left _ _))
        (LocalOrigin.Refines.join_right hup hua)
    have ho : (G1.termOrigin W Δ env2 b).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (href1.trans hpair)
        ((termOrigin_refines hup (fun hf => hfree (Or.inr hf))).trans
          (LocalOrigin.Refines.join_left _ _))
    exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), hu.trans ho,
      by simpa using hat.restrict ho⟩
  | neutral hv | pi hv | lamType hv | sort hv | nat hv | str hv | unused hv =>
    rw [Option.some.inj (hx.symm.trans hv)] at h
    simp at h

end Kernel.Proof.Nbe
