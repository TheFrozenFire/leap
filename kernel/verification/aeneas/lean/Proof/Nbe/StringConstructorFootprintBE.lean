import Proof.Nbe.StringConstructorBE
import Proof.Nbe.StringPrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- String constructor expansion preserves its input's reachable-local prefix. -/
theorem string_constructor_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnamed : NeedsBE.NamedSpec W names) (hnamedfp : NeedsBE.NamedFootprintSpec) :
    Contract.string_constructor_footprint W names (Proof.Core.body fs) := by
  intro self s out h G Δ a hinv ha hba hu bound hp hap
  dsimp only [Proof.Core.string_constructor, Proof.Core.body] at h
  obtain ⟨⟨r1, self1⟩, hlist, h⟩ := bind_eq_ok h
  obtain ⟨hfp1, hp1, hpr1⟩ := ih.string_list_footprint false self s _ hlist G Δ a hinv ha hba hu bound hp hap
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ := ih.string_list false self s _ hlist G Δ a hinv ha hba hu
  cases r1 with
  | Err err => cases Result.ok_injective h; exact ⟨hfp1, hp1, fun _ h => by cases h⟩
  | Ok li =>
    obtain ⟨L, hL, hscL, huL, hatL⟩ := hq1 li rfl
    have hLp := (hpr1 li rfl).code hL
    obtain ⟨⟨r2, self2⟩, hparts, h⟩ := bind_eq_ok h
    obtain ⟨hself2, hknown⟩ := string_parts_spec hinv1.world hparts
    change self2 = self1 at hself2
    subst self2
    cases r2 with
    | Err err => cases Result.ok_injective h; exact ⟨hfp1, hp1, fun _ h => by cases h⟩
    | Ok parts =>
      obtain ⟨ch, ni, co, cn, ol⟩ := parts
      have hol := (hknown ch ni co cn ol rfl).2.2.2.2
      obtain ⟨empty, he, h⟩ := bind_eq_ok h
      have hempty : empty.val = [] := by cases Result.ok_injective he; rfl
      obtain ⟨⟨olval, self3⟩, hnamed3, h⟩ := bind_eq_ok h
      have hlevels : List.Forall₂ (Rd.ofEngine names self1).LvlReads empty.val [] := by rw [hempty]; exact .nil
      obtain ⟨hfp3, hp3, hpr3⟩ := named_footprint (bound := bound) hnamed hnamedfp hinv1 (hinv1.world.declaredName hol.2) hlevels hnamed3
      obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
        named_closed (o := G.handles.val s) hnamed hinv1 (hinv1.world.declaredName hol.2) hlevels hnamed3
      obtain ⟨ol3, hnol⟩ := hq3 olval rfl
      have huo : (G.handles.val s).Allows Δ3 := (hf1.trans hf3).allows hu
      have hli : G3.UsableVal Δ3 li := by
        change (G3.handles.val li).Allows Δ3
        rw [hg3.valOrigin hL]; exact huL _ huo
      obtain ⟨hfp4, hp4, hpr4⟩ := ih.apply_footprint self3 olval li out h G3 Δ3 ol3.code L hinv3
        ol3.reads (hL.mono hs3) (ol3.closed _) (by rw [hf3.depth, hf1.depth]; exact hscL _ hba)
        (ol3.origin _ huo) hli bound hp3 ((hpr3 olval rfl).code ol3.reads) hLp
      exact ⟨hfp1.trans (hfp3.trans hfp4), hp4, hpr4⟩

end Kernel.Proof.Nbe
