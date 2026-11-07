import Proof.Nbe.TypingStateBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1048576

/-- Typing a neutral first types its head at the requested grade, then
traverses its eliminations with an empty checked prefix. -/
theorem spine_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (helims : NeutralElimsBT W names) (hheadValue : HeadValueBT W names) :
    Contract.spine_type W names (Proof.Core.body fs) := by
  intro check self h sp out hcall G Δ v ch es hinv hv hh hsp hb hu
  have ha : ReadsVal (Rd.ofEngine names self) v (.neutral ch es) := .neutral hv hh hsp
  have ho := (hinv.slotOriginsBT hv).2.2
  dsimp only [Proof.Core.spine_type, Proof.Core.body] at hcall
  obtain ⟨start, hstart, hcall⟩ := bind_eq_ok hcall
  cases check with
  | false =>
    obtain ⟨⟨r, en⟩, hhead, hstart⟩ := bind_eq_ok hstart
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.head_type self h _ hhead G Δ ch v
      hinv hh ⟨hb.1, trivial⟩ ho hu
    cases r with
    | Err err =>
      cases Result.ok_injective hstart
      cases Result.ok_injective hcall
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok t =>
      cases Result.ok_injective hstart
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t rfl
      have ho1 : G1.handles.val v = G.handles.val v := hg1.valBT ha
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := spineRest_specBT ih helims hheadValue hcall hi1
        (hs1.vals _ _ hv) (hh.mono hs1) (hsp.mono hs1) (hf1.depth ▸ hb)
        (by change (G1.handles.val v).Allows Δ1; rw [ho1]; exact LocalOrigin.allows_frameBT hu hf1)
        hT (fun k hk => hsc k ⟨hk.1, trivial⟩) (by rw [ho1]; exact hut) (by rwa [ho1])
      rw [ho1] at hq2
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, hq2⟩
  | true =>
    obtain ⟨⟨r, en⟩, hhead, hstart⟩ := bind_eq_ok hstart
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.checked_head_type self h _ hhead G Δ ch v
      hinv hh ⟨hb.1, trivial⟩ ho hu
    cases r with
    | Err err =>
      cases Result.ok_injective hstart
      cases Result.ok_injective hcall
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok t =>
      cases Result.ok_injective hstart
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t rfl
      have ho1 : G1.handles.val v = G.handles.val v := hg1.valBT ha
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := spineRest_specBT ih helims hheadValue hcall hi1
        (hs1.vals _ _ hv) (hh.mono hs1) (hsp.mono hs1) (hf1.depth ▸ hb)
        (by change (G1.handles.val v).Allows Δ1; rw [ho1]; exact LocalOrigin.allows_frameBT hu hf1)
        hT (fun k hk => hsc k ⟨hk.1, trivial⟩) (by rw [ho1]; exact hut) (by rwa [ho1])
      rw [ho1] at hq2
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, hq2⟩

end Kernel.Proof.Nbe
