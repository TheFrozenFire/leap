import Proof.Nbe.StringListBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Constructor expansion applies the declared String.ofList to the literal's derived character list. -/
theorem string_constructor_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) (hnamed : NeedsBE.NamedSpec W names) :
    Contract.string_constructor W names (Proof.Core.body fs) := by
  intro self s out h G Δ a hinv ha hba hu
  dsimp only [Proof.Core.string_constructor, Proof.Core.body] at h
  obtain ⟨⟨r1, self1⟩, hlist, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.string_list false self s _ hlist G Δ a hinv ha hba hu
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
  | Ok li =>
    obtain ⟨L, hL, hscL, huL, hatL⟩ := hq1 li rfl
    obtain ⟨⟨r2, self2⟩, hparts, h⟩ := bind_eq_ok h
    obtain ⟨hself2, hknown⟩ := string_parts_spec hinv1.world hparts
    change self2 = self1 at hself2
    subst self2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
    | Ok parts =>
      obtain ⟨ch, ni, co, cn, ol⟩ := parts
      obtain ⟨hch, hni, hco, hcn, hol⟩ := hknown _ _ _ _ _ rfl
      obtain ⟨empty, he, h⟩ := bind_eq_ok h
      have hempty : empty.val = [] := by cases Result.ok_injective he; rfl
      obtain ⟨⟨olval, self3⟩, hnamed3, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
        named_closed (o := G.handles.val s) hnamed hinv1 (hinv1.world.declaredName hol.2) (by rw [hempty]; exact .nil) hnamed3
      obtain ⟨ol3, hnol⟩ := hq3 olval rfl
      have huo : (G.handles.val s).Allows Δ3 := (hf1.trans hf3).allows hu
      have hli : G3.UsableVal Δ3 li := by
        change (G3.handles.val li).Allows Δ3
        rw [hg3.valOrigin hL]
        exact huL _ huo
      obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, hq4⟩ :=
        ih.apply self3 olval li out h G3 Δ3 ol3.code L hinv3 ol3.reads (hL.mono hs3)
          (ol3.closed _) (by rw [hf3.depth, hf1.depth]; exact hscL _ hba) (ol3.origin _ huo) hli
      have hoapp : (G3.pairOrigin olval li).Refines (G.handles.val s) := by
        apply LocalOrigin.Refines.join ol3.origin
        rw [hg3.valOrigin hL]
        exact huL
      refine ⟨G4, Δ4, hg1.trans (hg3.trans hg4 hs3) hs1, hf1.trans (hf3.trans hf4),
        hinv4, hs1.trans (hs3.trans hs4), fun v hv => ?_⟩
      obtain ⟨r, hr, hsc, hur, hatr⟩ := hq4 v hv
      refine ⟨r, hr, fun k hk => hsc k ⟨ol3.closed k, hscL k hk⟩, hur.trans hoapp, ?_⟩
      intro Δ'' hc ho hp hs
      obtain ⟨e, text, heq, hnode, hd⟩ :=
        hatL (Δ''.restrictTo G1.locals) rfl (by cases horg : G.handles.val s <;> simpa only [horg, LocalOrigin.Allows, Ctx.restrictTo] using ho)
          (hp.trans (hf3.trans hf4).extends_.params) (hs.trans (hf3.trans hf4).scope)
      have hlocals : FrameExtends (Δ''.restrictTo G1.locals) Δ'' := ⟨rfl, fun i l hl => by
        rw [hc]
        exact (hg3.trans hg4 hs3).locals _ _ _ hl⟩
      subst a
      exact .strCtor hnode (hd.locals_mono hlocals) hol hnol ((hatr.restrict hoapp) Δ'' hc ho hp hs)

end Kernel.Proof.Nbe
