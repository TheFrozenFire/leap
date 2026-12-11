module

public import LeapRefinement.Transfer.Twin.ParseViews

/-! Transfer lemmas for the `parse.views` loops: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `parse.views.ModuleViews.pop_ready_loop` sifts the ready heap, taking the smaller child by `name_precedes`. -/
theorem parse.views.ModuleViews.pop_ready_loop_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {first last i : Usize} {s : Str}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.pop_ready_loop self ready first last i s = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record self.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.pop_ready_loop self ready first last i s = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize × Usize × Str)
        (q : Cursor pureSignature) (w : alloc.vec.Vec Usize × Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.pop_ready_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
              ok w)) _
      ?_ () (self, ready, first, last, i, s) q r rest h
    intro _ ⟨mv, rd, f0, ls, iv, sv⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.pop_ready_loop]
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    rw [hi2, bind_ok]
    dsimp only at hrun ⊢
    obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
    by_cases hc : iv < i2
    · rw [dif_pos hc] at hbr
      obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨ch1, hch1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨ri1, hri1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨c1, midA, hbrA, hbr⟩ := MBody.evalWith_bind_ok hbr
      by_cases hc2 : ri1 < rd.len
      · rw [dif_pos hc2] at hbrA
        obtain ⟨vr, hvr, hbrA⟩ := bind_lift_ok hbrA
        obtain ⟨vc, hvc, hbrA⟩ := bind_lift_ok hbrA
        obtain ⟨b1, midB, hnb1, hbrA⟩ := bind_body_ok hbrA
        have hnb1' : parse.views.ModuleViews.name_precedes mv vr vc = ok b1 :=
          parse.views.ModuleViews.name_precedes_src hb' hq' hnb1
        obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hnb1
        have hqB : AllReplies (LegalReply pureClosures own) midB := by
          rw [hpre1] at hq'; exact allReplies_suffix hq'
        obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
        have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hqB
        by_cases hb1 : b1 = true
        · rw [if_pos hb1] at hv1c
          have hc1 : c1 = ri1 := (Result.ok_injective hv1c).symm
          subst c1
          obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
          obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
          have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
            parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
          obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
          have hqC : AllReplies (LegalReply pureClosures own) midC := by
            rw [hpre2] at hqA; exact allReplies_suffix hqA
          have hvv : v1 = vr := by rw [hvr] at hv1; exact (Result.ok_injective hv1).symm
          rw [hvv] at hnb2'
          obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
          by_cases hb2 : b2 = true
          · rw [if_pos hb2] at hv2
            obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
            obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
            have hi6v : i6 = vr := by rw [hvr] at hi6; exact (Result.ok_injective hi6).symm
            have hsv : sv0 = Sum.inr (mv, bk i6, f0, ls, ri1, sv) := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            have hcall1 : callCore () (mv, bk i6, f0, ls, ri1, sv) mid1 = ok (w0, mid0) :=
              MBody.evalWith_call_ok hrun
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_pos hc2, hvr,
              hvc, hnb1', hv1, if_pos hb1, hnb2', if_pos hb2, hi6] at ⊢
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, hbk] at ⊢
            rw [← hi6v] at ⊢
            first
              | show Std.bind (ok (Sum.inr (mv, bk i6, f0, ls, ri1, sv))) _ = ok w0
              | show Bind.bind (ok (Sum.inr (mv, bk i6, f0, ls, ri1, sv))) _ = ok w0
            first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
            show mv.pop_ready_loop (bk i6) f0 ls ri1 sv = ok w0
            exact (hcall () _ _ _ _ hcall1).2 hb' hq1
          · rw [if_neg hb2] at hv2
            have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_pos hc2, hvr,
              hvc, hnb1', hv1, if_pos hb1, hnb2', if_neg hb2] at ⊢
            exact (MBody.evalWith_lift_ok hrun).1
        · rw [if_neg hb1] at hv1c
          have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm
          subst c1
          obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
          obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
          have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
            parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
          have hvv : v1 = vc := by rw [hvc] at hv1; exact (Result.ok_injective hv1).symm
          rw [hvv] at hnb2'
          obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
          have hqC : AllReplies (LegalReply pureClosures own) midC := by
            rw [hpre2] at hqA; exact allReplies_suffix hqA
          obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
          by_cases hb2 : b2 = true
          · rw [if_pos hb2] at hv2
            obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
            obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
            have hiv : i6 = vc := by rw [hi6] at hvc; exact Result.ok_injective hvc
            rw [hiv] at hv2
            have hsv : sv0 = Sum.inr (mv, bk vc, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            have hcall1 : callCore () (mv, bk vc, f0, ls, ch1, sv) mid1 = ok (w0, mid0) :=
              MBody.evalWith_call_ok hrun
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_pos hc2, hvr,
              hvc, hnb1', hv1, if_neg hb1, hnb2', if_pos hb2, hi6] at ⊢
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, hbk] at ⊢
            trace_state
            first
              | show Std.bind (ok (Sum.inr (mv, bk vc, f0, ls, ch1, sv))) _ = ok w0
              | show Bind.bind (ok (Sum.inr (mv, bk vc, f0, ls, ch1, sv))) _ = ok w0
            first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
            show mv.pop_ready_loop (bk vc) f0 ls ch1 sv = ok w0
            exact (hcall () _ _ _ _ hcall1).2 hb' hq1
          · rw [if_neg hb2] at hv2
            have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_pos hc2, hvr,
              hvc, hnb1', hv1, if_neg hb1, hnb2', if_neg hb2] at ⊢
            exact (MBody.evalWith_lift_ok hrun).1
      · rw [dif_neg hc2] at hbrA
        obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
        have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hq'
        have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm
        subst c1
        obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
        obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
        have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
          parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
        have hqC : AllReplies (LegalReply pureClosures own) midC := by
          rw [hpre2] at hqA; exact allReplies_suffix hqA
        obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
        by_cases hb2 : b2 = true
        · rw [if_pos hb2] at hv2
          obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
          obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
          have hiv : i6 = v1 := by rw [hi6] at hv1; exact Result.ok_injective hv1
          rw [hiv] at hv2
          have hsv : sv0 = Sum.inr (mv, bk v1, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
          subst sv0
          dsimp only at hrun ⊢
          have hcall1 : callCore () (mv, bk v1, f0, ls, ch1, sv) mid1 = ok (w0, mid0) :=
            MBody.evalWith_call_ok hrun
          simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_neg hc2,
            hv1, hnb2', if_pos hb2] at ⊢
          simp only [Aeneas.Std.bind_tc_ok, bind_ok, hbk] at ⊢
          first
            | show Std.bind (ok (Sum.inr (mv, bk v1, f0, ls, ch1, sv))) _ = ok w0
            | show Bind.bind (ok (Sum.inr (mv, bk v1, f0, ls, ch1, sv))) _ = ok w0
          first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
          show mv.pop_ready_loop (bk v1) f0 ls ch1 sv = ok w0
          exact (hcall () _ _ _ _ hcall1).2 hb' hq1
        · rw [if_neg hb2] at hv2
          have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
          subst sv0
          dsimp only at hrun ⊢
          simp only [Aeneas.Std.bind_tc_ok, bind_ok, if_pos hc, ht1, hch1, hri1, if_neg hc2,
            hv1, hnb2', if_neg hb2] at ⊢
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

end Leap.Host.Transfer
