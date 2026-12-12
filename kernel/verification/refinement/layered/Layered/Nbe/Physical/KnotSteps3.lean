import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.DeltaArith
import Layered.Nbe.Physical.EvalApp
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.IotaHelpers
import Layered.Nbe.Physical.IotaQuot
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.StringsNats

/-! Knot step obligations for members 100..146. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Layered.Nbe.Physical

theorem step100 {W : World} {o : Option InputId} (x : In (100 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 100 x) (members 100 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor
      (fun arg => (members 100 arg).evalWith cc (members 100 arg).entry) q
      (show In (100 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c2_stepP
      (fun q hq => of_post22 (fun x w mid h => ((hcc 22 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post22 W x w) hq))
      q
      hleg
  change Post100 W x w
  exact post_of100 (F := fun arg => (members 100 arg).evalWith cc (members 100 arg).entry) hS run

theorem step101 {W : World} {o : Option InputId} (x : In (101 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 101 x) (members 101 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 101 arg).evalWith cc (members 101 arg).entry) q
      (show In (101 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c_stepP
      (fun q hq => of_post22 (fun x w mid h => ((hcc 22 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post22 W x w) hq))
      q
      hleg
  change Post101 W x w
  exact post_of101 (F := fun arg => (members 101 arg).evalWith cc (members 101 arg).entry) hS run

theorem step102 {W : World} {o : Option InputId} (x : In (102 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 102 x) (members 102 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor
      (fun arg => (members 102 arg).evalWith cc (members 102 arg).entry) q
      (show In (102 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57))) :=
    Layered.Nbe.Physical.projection_type_loop0_loop0_stepP
      hpre
      (fun q hq => of_post58 (fun x w mid h => ((hcc 58 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post58 W x w) hq))
      (fun q hq => of_post57 (fun x w mid h => ((hcc 57 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post57 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      (fun q hq => of_post15 (fun x w mid h => ((hcc 15 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post15 W x w) hq))
      (fun q hq => of_post18 (fun x w mid h => ((hcc 18 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post18 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.pi_uses_binder_src (by assumption) (by assumption) hb)
      (fun q hq => of_post102 (fun x w mid h => ((hcc 102 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post102 W x w) hq))
      q
      hleg
  change Post102 W x w
  exact post_of102 (F := fun arg => (members 102 arg).evalWith cc (members 102 arg).entry) hS run

theorem step103 {W : World} {o : Option InputId} (x : In (103 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 103 x) (members 103 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 103 arg).evalWith cc (members 103 arg).entry) q
      (show In (103 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_let_stepP
      (fun q hq => of_post104 (fun x w mid h => ((hcc 104 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post104 W x w) hq))
      q
      hleg
  change Post103 W x w
  exact post_of103 (F := fun arg => (members 103 arg).evalWith cc (members 103 arg).entry) hS run

theorem step104 {W : World} {o : Option InputId} (x : In (104 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 104 x) (members 104 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 104 arg).evalWith cc (members 104 arg).entry) q
      (show In (104 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_let_loop_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post104 (fun x w mid h => ((hcc 104 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post104 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post104 W x w
  exact post_of104 (F := fun arg => (members 104 arg).evalWith cc (members 104 arg).entry) hS run

theorem step105 {W : World} {o : Option InputId} (x : In (105 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 105 x) (members 105 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 105 arg).evalWith cc (members 105 arg).entry) q
      (show In (105 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post117 (fun x w mid h => ((hcc 117 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post117 W x w) hq))
      (fun q hq => of_post116 (fun x w mid h => ((hcc 116 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post116 W x w) hq))
      (fun q hq => of_post115 (fun x w mid h => ((hcc 115 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post115 W x w) hq))
      (fun q hq => of_post114 (fun x w mid h => ((hcc 114 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post114 W x w) hq))
      (fun q hq => of_post113 (fun x w mid h => ((hcc 113 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post113 W x w) hq))
      (fun q hq => of_post106 (fun x w mid h => ((hcc 106 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post106 W x w) hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.eval_const_head_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_peel_apps_from_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post105 W x w
  exact post_of105 (F := fun arg => (members 105 arg).evalWith cc (members 105 arg).entry) hS run

theorem step106 {W : World} {o : Option InputId} (x : In (106 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 106 x) (members 106 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor
      (fun arg => (members 106 arg).evalWith cc (members 106 arg).entry) q
      (show In (106 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post107 (fun x w mid h => ((hcc 107 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post107 W x w) hq))
      (fun q hq => of_post112 (fun x w mid h => ((hcc 112 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post112 W x w) hq))
      (fun q hq => of_post111 (fun x w mid h => ((hcc 111 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post111 W x w) hq))
      (fun q hq => of_post110 (fun x w mid h => ((hcc 110 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post110 W x w) hq))
      (fun q hq => of_post109 (fun x w mid h => ((hcc 109 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post109 W x w) hq))
      (fun q hq => of_post106 (fun x w mid h => ((hcc 106 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post106 W x w) hq))
      q
      hleg
  change Post106 W x w
  exact post_of106 (F := fun arg => (members 106 arg).evalWith cc (members 106 arg).entry) hS run

theorem step107 {W : World} {o : Option InputId} (x : In (107 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 107 x) (members 107 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor
      (fun arg => (members 107 arg).evalWith cc (members 107 arg).entry) q
      (show In (107 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7))) :=
    Layered.Nbe.Physical.PureTrial.eval_lam_args_stepP
      (fun q hq => of_post108 (fun x w mid h => ((hcc 108 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post108 W x w) hq))
      q
      hleg
  change Post107 W x w
  exact post_of107 (F := fun arg => (members 107 arg).evalWith cc (members 107 arg).entry) hS run

theorem step108 {W : World} {o : Option InputId} (x : In (108 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 108 x) (members 108 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor
      (fun arg => (members 108 arg).evalWith cc (members 108 arg).entry) q
      (show In (108 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) :=
    Layered.Nbe.Physical.PureTrial.eval_lam_args_loop_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post108 (fun x w mid h => ((hcc 108 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post108 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post108 W x w
  exact post_of108 (F := fun arg => (members 108 arg).evalWith cc (members 108 arg).entry) hS run

theorem step109 {W : World} {o : Option InputId} (x : In (109 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 109 x) (members 109 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor
      (fun arg => (members 109 arg).evalWith cc (members 109 arg).entry) q
      (show In (109 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop3_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post109 (fun x w mid h => ((hcc 109 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post109 W x w) hq))
      q
      hleg
  change Post109 W x w
  exact post_of109 (F := fun arg => (members 109 arg).evalWith cc (members 109 arg).entry) hS run

theorem step110 {W : World} {o : Option InputId} (x : In (110 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 110 x) (members 110 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor
      (fun arg => (members 110 arg).evalWith cc (members 110 arg).entry) q
      (show In (110 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop2_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post110 (fun x w mid h => ((hcc 110 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post110 W x w) hq))
      q
      hleg
  change Post110 W x w
  exact post_of110 (F := fun arg => (members 110 arg).evalWith cc (members 110 arg).entry) hS run

theorem step111 {W : World} {o : Option InputId} (x : In (111 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 111 x) (members 111 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor
      (fun arg => (members 111 arg).evalWith cc (members 111 arg).entry) q
      (show In (111 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop1_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post111 (fun x w mid h => ((hcc 111 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post111 W x w) hq))
      q
      hleg
  change Post111 W x w
  exact post_of111 (F := fun arg => (members 111 arg).evalWith cc (members 111 arg).entry) hS run

theorem step112 {W : World} {o : Option InputId} (x : In (112 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 112 x) (members 112 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor
      (fun arg => (members 112 arg).evalWith cc (members 112 arg).entry) q
      (show In (112 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop5_loop0_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post112 (fun x w mid h => ((hcc 112 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post112 W x w) hq))
      q
      hleg
  change Post112 W x w
  exact post_of112 (F := fun arg => (members 112 arg).evalWith cc (members 112 arg).entry) hS run

theorem step113 {W : World} {o : Option InputId} (x : In (113 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 113 x) (members 113 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor
      (fun arg => (members 113 arg).evalWith cc (members 113 arg).entry) q
      (show In (113 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop4_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post113 (fun x w mid h => ((hcc 113 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post113 W x w) hq))
      q
      hleg
  change Post113 W x w
  exact post_of113 (F := fun arg => (members 113 arg).evalWith cc (members 113 arg).entry) hS run

theorem step114 {W : World} {o : Option InputId} (x : In (114 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 114 x) (members 114 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (members 114 arg).evalWith cc (members 114 arg).entry) q
      (show In (114 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop3_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post114 (fun x w mid h => ((hcc 114 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post114 W x w) hq))
      q
      hleg
  change Post114 W x w
  exact post_of114 (F := fun arg => (members 114 arg).evalWith cc (members 114 arg).entry) hS run

theorem step115 {W : World} {o : Option InputId} (x : In (115 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 115 x) (members 115 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (members 115 arg).evalWith cc (members 115 arg).entry) q
      (show In (115 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop2_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post115 (fun x w mid h => ((hcc 115 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post115 W x w) hq))
      q
      hleg
  change Post115 W x w
  exact post_of115 (F := fun arg => (members 115 arg).evalWith cc (members 115 arg).entry) hS run

theorem step116 {W : World} {o : Option InputId} (x : In (116 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 116 x) (members 116 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor
      (fun arg => (members 116 arg).evalWith cc (members 116 arg).entry) q
      (show In (116 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop1_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post116 (fun x w mid h => ((hcc 116 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post116 W x w) hq))
      q
      hleg
  change Post116 W x w
  exact post_of116 (F := fun arg => (members 116 arg).evalWith cc (members 116 arg).entry) hS run

theorem step117 {W : World} {o : Option InputId} (x : In (117 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 117 x) (members 117 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor
      (fun arg => (members 117 arg).evalWith cc (members 117 arg).entry) q
      (show In (117 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) :=
    Layered.Nbe.Physical.PureTrial.eval_app_loop0_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post117 (fun x w mid h => ((hcc 117 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post117 W x w) hq))
      q
      hleg
  change Post117 W x w
  exact post_of117 (F := fun arg => (members 117 arg).evalWith cc (members 117 arg).entry) hS run

theorem step118 {W : World} {o : Option InputId} (x : In (118 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 118 x) (members 118 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 118 arg).evalWith cc (members 118 arg).entry) q
      (show In (118 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.scoped_eval_stepP
      (fun q hq => of_post119 (fun x w mid h => ((hcc 119 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post119 W x w) hq))
      q
      hleg
  change Post118 W x w
  exact post_of118 (F := fun arg => (members 118 arg).evalWith cc (members 118 arg).entry) hS run

theorem step119 {W : World} {o : Option InputId} (x : In (119 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 119 x) (members 119 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (members 119 arg).evalWith cc (members 119 arg).entry) q
      (show In (119 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.scoped_eval_closure_stepP
      (fun q hq => of_post14 (fun x w mid h => ((hcc 14 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post14 W x w) hq))
      q
      hleg
  change Post119 W x w
  exact post_of119 (F := fun arg => (members 119 arg).evalWith cc (members 119 arg).entry) hS run

theorem step120 {W : World} {o : Option InputId} (x : In (120 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 120 x) (members 120 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (members 120 arg).evalWith cc (members 120 arg).entry) q
      (show In (120 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_closure1_stepP
      (fun q hq => of_post14 (fun x w mid h => ((hcc 14 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post14 W x w) hq))
      q
      hleg
  change Post120 W x w
  exact post_of120 (F := fun arg => (members 120 arg).evalWith cc (members 120 arg).entry) hS run

theorem step121 {W : World} {o : Option InputId} (x : In (121 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 121 x) (members 121 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (members 121 arg).evalWith cc (members 121 arg).entry) q
      (show In (121 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_closure_stepP
      (fun q hq => of_post14 (fun x w mid h => ((hcc 14 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post14 W x w) hq))
      q
      hleg
  change Post121 W x w
  exact post_of121 (F := fun arg => (members 121 arg).evalWith cc (members 121 arg).entry) hS run

theorem step122 {W : World} {o : Option InputId} (x : In (122 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 122 x) (members 122 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SameFamilySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 122 arg).evalWith cc (members 122 arg).entry) q
      (show In (122 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.same_family_instance_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post123 (fun x w mid h => ((hcc 123 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post123 W x w) hq))
      (by intros; exact KnotSrc.levels_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post122 W x w
  exact post_of122 (F := fun arg => (members 122 arg).evalWith cc (members 122 arg).entry) hS run

theorem step123 {W : World} {o : Option InputId} (x : In (123 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 123 x) (members 123 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 123 arg).evalWith cc (members 123 arg).entry) q
      (show In (123 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.same_family_instance_loop_stepP
      hpre
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post123 (fun x w mid h => ((hcc 123 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post123 W x w) hq))
      q
      hleg
  change Post123 W x w
  exact post_of123 (F := fun arg => (members 123 arg).evalWith cc (members 123 arg).entry) hS run

theorem step124 {W : World} {o : Option InputId} (x : In (124 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 124 x) (members 124 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 124 arg).evalWith cc (members 124 arg).entry) q
      (show In (124 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.major_premise_stepP
      hpre
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      (fun q hq => of_post125 (fun x w mid h => ((hcc 125 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post125 W x w) hq))
      q
      hleg
  change Post124 W x w
  exact post_of124 (F := fun arg => (members 124 arg).evalWith cc (members 124 arg).entry) hS run

theorem step125 {W : World} {o : Option InputId} (x : In (125 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 125 x) (members 125 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 125 arg).evalWith cc (members 125 arg).entry) q
      (show In (125 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.major_premise_loop_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post125 (fun x w mid h => ((hcc 125 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post125 W x w) hq))
      (by intros; exact KnotSrc.major_function_expected_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post125 W x w
  exact post_of125 (F := fun arg => (members 125 arg).evalWith cc (members 125 arg).entry) hS run

theorem step126 {W : World} {o : Option InputId} (x : In (126 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 126 x) (members 126 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IotaSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 126 arg).evalWith cc (members 126 arg).entry) q
      (show In (126 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.iota_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.nat_constructor_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_positive_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post135 (fun x w mid h => ((hcc 135 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post135 W x w) hq))
      (fun q hq => of_post129 (fun x w mid h => ((hcc 129 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post129 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post68 (fun x w mid h => ((hcc 68 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post68 W x w) hq))
      (fun q hq => of_post124 (fun x w mid h => ((hcc 124 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post124 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post48 (fun x w mid h => ((hcc 48 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post48 W x w) hq))
      (fun q hq => of_post127 (fun x w mid h => ((hcc 127 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post127 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post122 (fun x w mid h => ((hcc 122 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post122 W x w) hq))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post6 (fun x w mid h => ((hcc 6 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post6 W x w) hq))
      q
      hleg
  change Post126 W x w
  exact post_of126 (F := fun arg => (members 126 arg).evalWith cc (members 126 arg).entry) hS run

theorem step127 {W : World} {o : Option InputId} (x : In (127 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 127 x) (members 127 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 127 arg).evalWith cc (members 127 arg).entry) q
      (show In (127 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.constructor_of_family_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post128 (fun x w mid h => ((hcc 128 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post128 W x w) hq))
      (by intros; exact KnotSrc.levels_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post127 W x w
  exact post_of127 (F := fun arg => (members 127 arg).evalWith cc (members 127 arg).entry) hS run

theorem step128 {W : World} {o : Option InputId} (x : In (128 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 128 x) (members 128 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 128 arg).evalWith cc (members 128 arg).entry) q
      (show In (128 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.constructor_of_family_loop_stepP
      hpre
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post128 (fun x w mid h => ((hcc 128 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post128 W x w) hq))
      q
      hleg
  change Post128 W x w
  exact post_of128 (F := fun arg => (members 128 arg).evalWith cc (members 128 arg).entry) hS run

theorem step129 {W : World} {o : Option InputId} (x : In (129 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 129 x) (members 129 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 129 arg).evalWith cc (members 129 arg).entry) q
      (show In (129 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.structure_eta_stepP
      hpre
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      (fun q hq => of_post131 (fun x w mid h => ((hcc 131 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post131 W x w) hq))
      (fun q hq => of_post130 (fun x w mid h => ((hcc 130 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post130 W x w) hq))
      (fun q hq => of_post6 (fun x w mid h => ((hcc 6 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post6 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.decl_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.terms_positive_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.positive_instance_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.constant_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post129 W x w
  exact post_of129 (F := fun arg => (members 129 arg).evalWith cc (members 129 arg).entry) hS run

theorem step130 {W : World} {o : Option InputId} (x : In (130 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 130 x) (members 130 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (members 130 arg).evalWith cc (members 130 arg).entry) q
      (show In (130 : Fin 147) from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.structure_eta_loop_stepP
      hpre
      (fun q hq => of_post15 (fun x w mid h => ((hcc 15 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post15 W x w) hq))
      (fun q hq => of_post130 (fun x w mid h => ((hcc 130 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post130 W x w) hq))
      q
      hleg
  change Post130 W x w
  exact post_of130 (F := fun arg => (members 130 arg).evalWith cc (members 130 arg).entry) hS run

theorem step131 {W : World} {o : Option InputId} (x : In (131 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 131 x) (members 131 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 131 arg).evalWith cc (members 131 arg).entry) q
      (show In (131 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.proof_only_structure_stepP
      hpre
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      (fun q hq => of_post132 (fun x w mid h => ((hcc 132 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post132 W x w) hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post131 W x w
  exact post_of131 (F := fun arg => (members 131 arg).evalWith cc (members 131 arg).entry) hS run

theorem step132 {W : World} {o : Option InputId} (x : In (132 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 132 x) (members 132 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 132 arg).evalWith cc (members 132 arg).entry) q
      (show In (132 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.proof_only_structure_loop_stepP
      hpre
      (fun q hq => of_post133 (fun x w mid h => ((hcc 133 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post133 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post132 (fun x w mid h => ((hcc 132 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post132 W x w) hq))
      q
      hleg
  change Post132 W x w
  exact post_of132 (F := fun arg => (members 132 arg).evalWith cc (members 132 arg).entry) hS run

theorem step133 {W : World} {o : Option InputId} (x : In (133 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 133 x) (members 133 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : FieldsAreProofsSpec W (fun a1 a2 => atCursor
      (fun arg => (members 133 arg).evalWith cc (members 133 arg).entry) q
      (show In (133 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.fields_are_proofs_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      (fun q hq => of_post134 (fun x w mid h => ((hcc 134 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post134 W x w) hq))
      q
      hleg
  change Post133 W x w
  exact post_of133 (F := fun arg => (members 133 arg).evalWith cc (members 133 arg).entry) hS run

theorem step134 {W : World} {o : Option InputId} (x : In (134 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 134 x) (members 134 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 134 arg).evalWith cc (members 134 arg).entry) q
      (show In (134 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.fields_are_proofs_closure_stepP
      hpre
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post133 (fun x w mid h => ((hcc 133 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post133 W x w) hq))
      q
      hleg
  change Post134 W x w
  exact post_of134 (F := fun arg => (members 134 arg).evalWith cc (members 134 arg).entry) hS run

theorem step135 {W : World} {o : Option InputId} (x : In (135 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 135 x) (members 135 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 135 arg).evalWith cc (members 135 arg).entry) q
      (show In (135 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.k_constructor_stepP
      hpre
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post6 (fun x w mid h => ((hcc 6 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post6 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.constant_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post135 W x w
  exact post_of135 (F := fun arg => (members 135 arg).evalWith cc (members 135 arg).entry) hS run

theorem step136 {W : World} {o : Option InputId} (x : In (136 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 136 x) (members 136 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (members 136 arg).evalWith cc (members 136 arg).entry) q
      (show In (136 : Fin 147) from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.PureTrial.unfold_stepP
      hpre
      (fun q hq => of_post140 (fun x w mid h => ((hcc 140 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post140 W x w) hq))
      (fun q hq => of_post137 (fun x w mid h => ((hcc 137 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post137 W x w) hq))
      q
      hleg
  change Post136 W x w
  exact post_of136 (F := fun arg => (members 136 arg).evalWith cc (members 136 arg).entry) hS run

theorem step137 {W : World} {o : Option InputId} (x : In (137 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 137 x) (members 137 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 137 arg).evalWith cc (members 137 arg).entry) q
      (show In (137 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.unfold_body_stepP
      hpre
      (fun q hq => of_post139 (fun x w mid h => ((hcc 139 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post139 W x w) hq))
      (fun q hq => of_post138 (fun x w mid h => ((hcc 138 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post138 W x w) hq))
      q
      hleg
  change Post137 W x w
  exact post_of137 (F := fun arg => (members 137 arg).evalWith cc (members 137 arg).entry) hS run

theorem step138 {W : World} {o : Option InputId} (x : In (138 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 138 x) (members 138 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplySpineSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 138 arg).evalWith cc (members 138 arg).entry) q
      (show In (138 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_spine_stepP
      (fun q hq => of_post6 (fun x w mid h => ((hcc 6 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post6 W x w) hq))
      q
      hleg
  change Post138 W x w
  exact post_of138 (F := fun arg => (members 138 arg).evalWith cc (members 138 arg).entry) hS run

theorem step139 {W : World} {o : Option InputId} (x : In (139 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 139 x) (members 139 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : DefinitionSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 139 arg).evalWith cc (members 139 arg).entry) q
      (show In (139 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.definition_stepP
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      q
      hleg
  change Post139 W x w
  exact post_of139 (F := fun arg => (members 139 arg).evalWith cc (members 139 arg).entry) hS run

theorem step140 {W : World} {o : Option InputId} (x : In (140 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 140 x) (members 140 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 140 arg).evalWith cc (members 140 arg).entry) q
      (show In (140 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.native_arithmetic_stepP
      hpre
      (by intros; exact KnotSrc.view_name_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.known_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post141 (fun x w mid h => ((hcc 141 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post141 W x w) hq))
      q
      hleg
  change Post140 W x w
  exact post_of140 (F := fun arg => (members 140 arg).evalWith cc (members 140 arg).entry) hS run

theorem step141 {W : World} {o : Option InputId} (x : In (141 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 141 x) (members 141 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 141 arg).evalWith cc (members 141 arg).entry) q
      (show In (141 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.native_operands_stepP
      hpre
      (fun q hq => of_post146 (fun x w mid h => ((hcc 146 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post146 W x w) hq))
      (fun q hq => of_post142 (fun x w mid h => ((hcc 142 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post142 W x w) hq))
      q
      hleg
  change Post141 W x w
  exact post_of141 (F := fun arg => (members 141 arg).evalWith cc (members 141 arg).entry) hS run

theorem step142 {W : World} {o : Option InputId} (x : In (142 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 142 x) (members 142 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 142 arg).evalWith cc (members 142 arg).entry) q
      (show In (142 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.increment_operand_stepP
      (fun q hq => of_post143 (fun x w mid h => ((hcc 143 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post143 W x w) hq))
      q
      hleg
  change Post142 W x w
  exact post_of142 (F := fun arg => (members 142 arg).evalWith cc (members 142 arg).entry) hS run

theorem step143 {W : World} {o : Option InputId} (x : In (143 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 143 x) (members 143 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => atCursor
      (fun arg => (members 143 arg).evalWith cc (members 143 arg).entry) q
      (show In (143 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))) :=
    Layered.Nbe.Physical.PureTrial.increment_operand_loop_stepP
      hpre
      (fun q hq => of_post3 (fun x w mid h => ((hcc 3 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post3 W x w) hq))
      (fun q hq => of_post144 (fun x w mid h => ((hcc 144 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post144 W x w) hq))
      (fun q hq => of_post137 (fun x w mid h => ((hcc 137 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post137 W x w) hq))
      (fun q hq => of_post143 (fun x w mid h => ((hcc 143 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post143 W x w) hq))
      q
      hleg
  change Post143 W x w
  exact post_of143 (F := fun arg => (members 143 arg).evalWith cc (members 143 arg).entry) hS run

theorem step144 {W : World} {o : Option InputId} (x : In (144 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 144 x) (members 144 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : AsNatSpec W (fun a1 a2 => atCursor
      (fun arg => (members 144 arg).evalWith cc (members 144 arg).entry) q
      (show In (144 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.nat_from_whnf_stepP
      (fun q hq => of_post145 (fun x w mid h => ((hcc 145 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post145 W x w) hq))
      q
      hleg
  change Post144 W x w
  exact post_of144 (F := fun arg => (members 144 arg).evalWith cc (members 144 arg).entry) hS run

theorem step145 {W : World} {o : Option InputId} (x : In (145 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 145 x) (members 145 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NatFromWhnfLoopSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 145 arg).evalWith cc (members 145 arg).entry) q
      (show In (145 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.nat_from_whnf_loop_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post145 (fun x w mid h => ((hcc 145 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post145 W x w) hq))
      q
      hleg
  change Post145 W x w
  exact post_of145 (F := fun arg => (members 145 arg).evalWith cc (members 145 arg).entry) hS run

theorem step146 {W : World} {o : Option InputId} (x : In (146 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 146 x) (members 146 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : AsNatSpec W (fun a1 a2 => atCursor
      (fun arg => (members 146 arg).evalWith cc (members 146 arg).entry) q
      (show In (146 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.as_nat_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post144 (fun x w mid h => ((hcc 144 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post144 W x w) hq))
      q
      hleg
  change Post146 W x w
  exact post_of146 (F := fun arg => (members 146 arg).evalWith cc (members 146 arg).entry) hS run

end Layered.Nbe.Physical.Knot
