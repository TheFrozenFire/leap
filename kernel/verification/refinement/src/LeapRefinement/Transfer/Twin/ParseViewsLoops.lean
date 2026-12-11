module

public import LeapRefinement.Transfer.Twin.ParseViews

/-! Transfer lemmas for the `parse.views` loops: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `parse.views.ModuleViews.push_ready_loop` sifts a newly appended module up the ready heap, swapping it with each
parent it precedes. -/
theorem parse.views.ModuleViews.push_ready_loop_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module i : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.push_ready_loop self ready module i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record self.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.push_ready_loop self ready module i = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize)
        (q : Cursor pureSignature) (w : alloc.vec.Vec Usize × Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.push_ready_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
      ?_ () (self, ready, module, i) q r rest h
    intro _ ⟨mv, rd, md, iv⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.push_ready_loop]
    obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
    by_cases hc : (iv != 0#usize) = true
    · rw [dif_pos hc] at hbr
      obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨par, hpar, hbr⟩ := bind_lift_ok hbr
      obtain ⟨pr, hpr, hbr⟩ := bind_lift_ok hbr
      obtain ⟨b1, midB, hnb, hbr⟩ := bind_body_ok hbr
      have hnb' : parse.views.ModuleViews.name_precedes mv md pr = ok b1 :=
        parse.views.ModuleViews.name_precedes_src hb' hq' hnb
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hnb
      have hqB : AllReplies (LegalReply pureClosures own) midB := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hqB
      by_cases hb1 : b1 = true
      · rw [if_pos hb1] at hv
        obtain ⟨i6, hi6, hv⟩ := bind_eq_ok hv
        obtain ⟨_, bk⟩ := i6
        have hsv : sv0 = Sum.inr (mv, bk pr, md, par) := (Result.ok_injective hv).symm
        subst sv0
        dsimp only at hrun ⊢
        have hcall1 : callCore () (mv, bk pr, md, par) mid1 = ok (w0, mid0) :=
          MBody.evalWith_call_ok hrun
        simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hpar, hpr, hnb', if_pos hb1,
          hi6] at ⊢
        show Std.bind (ok (Sum.inr (mv, bk pr, md, par))) _ = ok w0
        rw [bind_ok]
        show mv.push_ready_loop (bk pr) md par = ok w0
        exact (hcall () _ _ _ _ hcall1).2 hb' hq1
      · rw [if_neg hb1] at hv
        have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
        subst sv0
        dsimp only at hrun ⊢
        simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hpar, hpr, hnb', if_neg hb1]
          at ⊢
        exact (MBody.evalWith_lift_ok hrun).1
    · rw [dif_neg hc] at hbr
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hq'
      have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
      subst sv0
      dsimp only at hrun ⊢
      simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_neg hc] at ⊢
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hb hq

/-- `parse.views.ModuleViews.push_ready` appends a module to the ready heap and sifts it up. -/
theorem parse.views.ModuleViews.push_ready_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).entry q = ok (r, rest)) :
    parse.views.ModuleViews.push_ready self ready module = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready.eq_body] at h
  unfold parse.views.ModuleViews.push_ready
  obtain ⟨rd1, hrd1, h⟩ := body_bind_lift_ok h
  rw [hrd1, bind_ok]
  obtain ⟨lp, mid, hloop, h⟩ := body_bind_ok h
  have hloop' : parse.views.ModuleViews.push_ready_loop self rd1 module ready.len = ok lp :=
    parse.views.ModuleViews.push_ready_loop_src hb hq hloop
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hloop
  have hq1 : AllReplies (LegalReply pureClosures own) mid := by
    rw [hpre] at hq; exact allReplies_suffix hq
  rw [hloop', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
