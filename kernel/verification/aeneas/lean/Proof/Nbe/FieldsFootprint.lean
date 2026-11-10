import Proof.Nbe.ScalarBinderFootprint
import Proof.Nbe.ReductionFields

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The proof-field binder callback instantiates and tests within its operands' common prefix. -/
theorem fields_are_proofs_binder_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (prop : ScalarFootprintContract W names (Proof.Core.fields_are_proofs fs)) :
    Scalar2FootprintContract W names (fun self p x =>
      Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  dsimp only [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, bounded⟩ := instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | Ok b =>
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, useB, _⟩ := result1 b rfl
    obtain ⟨B', hB', withinB⟩ := bounded b rfl
    cases Reads.functional hB' hB
    obtain ⟨foot2, prefixes2⟩ := prop en b out call G1 Δ1 B inv1 hB
      (scopeB _ ⟨frame1.depth ▸ bp, frame1.depth ▸ bx⟩)
      (useB _ (frame1.usable (LocalOrigin.join_allows up ux))) n prefixes1 withinB
    exact ⟨foot.trans foot2, prefixes2⟩

/-- The fields test checks each domain is a proposition before traversing its binder. -/
theorem fields_are_proofs_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (prop : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (binder : Scalar2FootprintContract W names (fun self p x =>
      Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs p (self, x))) :
    ScalarFootprintContract W names (Proof.Core.fields_are_proofs (Proof.Core.body fs)) := by
  intro self ty out h G Δ T hinv hT hb hu n prefixes bounded
  dsimp only [Proof.Core.fields_are_proofs, Proof.Core.body] at h
  obtain ⟨⟨r, en1⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.whnf self ty _ hw G Δ T hinv hT hb hu
  obtain ⟨foot1, prefixes1, bounded1⟩ := whnf self ty _ hw G Δ T hinv hT hb hu n prefixes bounded
  cases r with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1⟩
  | Ok P =>
    obtain ⟨a, ha, hsca, hua, hata⟩ := hq1 P rfl
    obtain ⟨a', ha', withinP⟩ := bounded1 P rfl
    cases Reads.functional ha' ha
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective hv
    obtain ⟨pi, hpi, h⟩ := bind_eq_ok h
    split at h
    · rename_i htrue
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨rd, en2⟩, hd, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.lam_domain en1 P _ hd G1 Δ1 a hinv1 ha
          (by rw [hfg1.depth]; exact hsca _ hb) (hua _ (hfg1.usable hu))
      obtain ⟨foot2, prefixes2, bounded2⟩ := ih.lam_domain_footprint en1 P _ hd G1 Δ1 a hinv1 ha
        (hfg1.depth ▸ hsca _ hb) (hua _ (hfg1.usable hu)) n prefixes1 withinP
      cases rd with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      | Ok dom =>
        obtain ⟨D, hD, hscD, huD, hatD⟩ := hq2 dom rfl
        obtain ⟨D', hD', withinD⟩ := bounded2 dom rfl
        cases Reads.functional hD' hD
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨⟨rp, en3⟩, hp, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
          ih.is_prop_type en2 dom _ hp G2 Δ2 D hinv2 hD
            (by rw [hfg2.depth, hfg1.depth]; exact hscD _ (hsca _ hb))
            (huD _ (hfg2.usable (hua _ (hfg1.usable hu))))
        obtain ⟨foot3, prefixes3⟩ := prop en2 dom _ hp G2 Δ2 D hinv2 hD
          (by rw [hfg2.depth, hfg1.depth]; exact hscD _ (hsca _ hb))
          (huD _ (hfg2.usable (hua _ (hfg1.usable hu)))) n prefixes2 withinD
        cases rp with
        | Err err =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩
        | Ok prop =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i hprop
            have hua3 : UsableBy (G.handles.val ty) (G3.handles.val P) := by
              rw [(hg2.trans hg3 hx2).val_read ha]; exact hua
            have huD3 : UsableBy (G.handles.val ty) (G3.handles.val dom) := by
              rw [hg3.val_read hD]; exact huD.trans hua
            have hu3 := (hfg1.trans (hfg2.trans hfg3)).usable hu
            obtain ⟨foot4, prefixes4⟩ := under_scalar_footprint
              { call_once := Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs }
              binder en3 dom P out h G3 Δ3 D a hinv3 (hD.mono hx3.toStoreExtends) ((ha.mono hx2.toStoreExtends).mono hx3.toStoreExtends)
              (by rw [hfg3.depth, hfg2.depth, hfg1.depth]; exact hscD _ (hsca _ hb))
              (by rw [hfg3.depth, hfg2.depth, hfg1.depth]; exact hsca _ hb)
              (huD3 _ hu3) (hua3 _ hu3) n prefixes3 withinD withinP
            exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4⟩
          · rename_i hfalse
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩
    · rename_i hfalse
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1⟩

end Kernel.Proof.Nbe
