import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.Apply
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.BindersEtaUnit
import Layered.Nbe.Physical.Conv
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.EvalLeaf
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.IotaQuot
import Layered.Nbe.Physical.Locals
import Layered.Nbe.Physical.Project
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.SortProp
import Layered.Nbe.Physical.Step
import Layered.Nbe.Physical.ValueType
import Layered.Nbe.Physical.Whnf

/-! Knot step obligations for members 0..49. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Layered.Nbe.Physical

theorem step0 {W : World} {o : Option InputId} (x : In (0 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 0 x) (members 0 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NeutralWhnfSpec W (fun a1 a2 => atCursor
      (fun arg => (members 0 arg).evalWith cc (members 0 arg).entry) q
      (show In (0 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.scoped_whnf_stepP
      (fun q hq => of_post1 (fun x w mid h => ((hcc 1 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post1 W x w) hq))
      q
      hleg
  change Post0 W x w
  exact post_of0 (F := fun arg => (members 0 arg).evalWith cc (members 0 arg).entry) hS run

theorem step1 {W : World} {o : Option InputId} (x : In (1 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 1 x) (members 1 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : NeutralWhnfSpec W (fun a1 a2 => atCursor
      (fun arg => (members 1 arg).evalWith cc (members 1 arg).entry) q
      (show In (1 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.whnf_walk_stepP
      (fun q hq => of_post2 (fun x w mid h => ((hcc 2 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post2 W x w) hq))
      q
      hleg
  change Post1 W x w
  exact post_of1 (F := fun arg => (members 1 arg).evalWith cc (members 1 arg).entry) hS run

theorem step2 {W : World} {o : Option InputId} (x : In (2 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 2 x) (members 2 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 2 arg).evalWith cc (members 2 arg).entry) q
      (show In (2 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.whnf_walk_loop0_stepP
      hpre
      (fun q hq => of_post3 (fun x w mid h => ((hcc 3 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post3 W x w) hq))
      (fun q hq => of_post2 (fun x w mid h => ((hcc 2 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post2 W x w) hq))
      q
      hleg
  change Post2 W x w
  exact post_of2 (F := fun arg => (members 2 arg).evalWith cc (members 2 arg).entry) hS run

theorem step3 {W : World} {o : Option InputId} (x : In (3 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 3 x) (members 3 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 3 arg).evalWith cc (members 3 arg).entry) q
      (show In (3 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.step_stepP
      (fun q hq => of_post4 (fun x w mid h => ((hcc 4 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post4 W x w) hq))
      q
      hleg
  change Post3 W x w
  exact post_of3 (F := fun arg => (members 3 arg).evalWith cc (members 3 arg).entry) hS run

theorem step4 {W : World} {o : Option InputId} (x : In (4 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 4 x) (members 4 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StepClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 4 arg).evalWith cc (members 4 arg).entry) q
      (show In (4 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.step_closure_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post138 (fun x w mid h => ((hcc 138 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post138 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post15 (fun x w mid h => ((hcc 15 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post15 W x w) hq))
      (fun q hq => of_post136 (fun x w mid h => ((hcc 136 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post136 W x w) hq))
      (fun q hq => of_post126 (fun x w mid h => ((hcc 126 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post126 W x w) hq))
      (fun q hq => of_post5 (fun x w mid h => ((hcc 5 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post5 W x w) hq))
      q
      hleg
  change Post4 W x w
  exact post_of4 (F := fun arg => (members 4 arg).evalWith cc (members 4 arg).entry) hS run

theorem step5 {W : World} {o : Option InputId} (x : In (5 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 5 x) (members 5 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : QuotSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 5 arg).evalWith cc (members 5 arg).entry) q
      (show In (5 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.quot_stepP
      hpre
      (by intros; exact KnotSrc.view_class_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_positive_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post124 (fun x w mid h => ((hcc 124 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post124 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post122 (fun x w mid h => ((hcc 122 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post122 W x w) hq))
      (fun q hq => of_post6 (fun x w mid h => ((hcc 6 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post6 W x w) hq))
      q
      hleg
  change Post5 W x w
  exact post_of5 (F := fun arg => (members 5 arg).evalWith cc (members 5 arg).entry) hS run

theorem step6 {W : World} {o : Option InputId} (x : In (6 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 6 x) (members 6 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplyManySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 6 arg).evalWith cc (members 6 arg).entry) q
      (show In (6 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_many_stepP
      (fun q hq => of_post7 (fun x w mid h => ((hcc 7 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post7 W x w) hq))
      q
      hleg
  change Post6 W x w
  exact post_of6 (F := fun arg => (members 6 arg).evalWith cc (members 6 arg).entry) hS run

theorem step7 {W : World} {o : Option InputId} (x : In (7 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 7 x) (members 7 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 7 arg).evalWith cc (members 7 arg).entry) q
      (show In (7 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.apply_many_loop_stepP
      hpre
      (fun q hq => of_post7 (fun x w mid h => ((hcc 7 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post7 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (by intros; exact KnotSrc.apply_many_loop0_loop0_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post7 W x w
  exact post_of7 (F := fun arg => (members 7 arg).evalWith cc (members 7 arg).entry) hS run

theorem step8 {W : World} {o : Option InputId} (x : In (8 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 8 x) (members 8 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ApplySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 8 arg).evalWith cc (members 8 arg).entry) q
      (show In (8 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.apply_stepP
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      q
      hleg
  change Post8 W x w
  exact post_of8 (F := fun arg => (members 8 arg).evalWith cc (members 8 arg).entry) hS run

theorem step9 {W : World} {o : Option InputId} (x : In (9 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 9 x) (members 9 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 9 arg).evalWith cc (members 9 arg).entry) q
      (show In (9 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_under_args_stepP
      (fun q hq => of_post10 (fun x w mid h => ((hcc 10 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post10 W x w) hq))
      q
      hleg
  change Post9 W x w
  exact post_of9 (F := fun arg => (members 9 arg).evalWith cc (members 9 arg).entry) hS run

theorem step10 {W : World} {o : Option InputId} (x : In (10 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 10 x) (members 10 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (members 10 arg).evalWith cc (members 10 arg).entry) q
      (show In (10 : Fin 147) from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.eval_under_args_mut_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post11 (fun x w mid h => ((hcc 11 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post11 W x w) hq))
      (fun q hq => of_post12 (fun x w mid h => ((hcc 12 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post12 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.mask_from_packed_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post10 W x w
  exact post_of10 (F := fun arg => (members 10 arg).evalWith cc (members 10 arg).entry) hS run

theorem step11 {W : World} {o : Option InputId} (x : In (11 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 11 x) (members 11 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 11 arg).evalWith cc (members 11 arg).entry) q
      (show In (11 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_memo_stepP
      (fun q hq => of_post121 (fun x w mid h => ((hcc 121 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post121 W x w) hq))
      (fun q hq => of_post120 (fun x w mid h => ((hcc 120 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post120 W x w) hq))
      (fun q hq => of_post12 (fun x w mid h => ((hcc 12 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post12 W x w) hq))
      (by intros; exact KnotSrc.fast_key_env_inline_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post11 W x w
  exact post_of11 (F := fun arg => (members 11 arg).evalWith cc (members 11 arg).entry) hS run

theorem step12 {W : World} {o : Option InputId} (x : In (12 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 12 x) (members 12 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 12 arg).evalWith cc (members 12 arg).entry) q
      (show In (12 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_memo_keyed_stepP
      (fun q hq => of_post118 (fun x w mid h => ((hcc 118 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post118 W x w) hq))
      (fun q hq => of_post13 (fun x w mid h => ((hcc 13 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post13 W x w) hq))
      q
      hleg
  change Post12 W x w
  exact post_of12 (F := fun arg => (members 12 arg).evalWith cc (members 12 arg).entry) hS run

theorem step13 {W : World} {o : Option InputId} (x : In (13 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 13 x) (members 13 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor
      (fun arg => (members 13 arg).evalWith cc (members 13 arg).entry) q
      (show In (13 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.eval_memo_keyed_closure_stepP
      (fun q hq => of_post14 (fun x w mid h => ((hcc 14 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post14 W x w) hq))
      q
      hleg
  change Post13 W x w
  exact post_of13 (F := fun arg => (members 13 arg).evalWith cc (members 13 arg).entry) hS run

theorem step14 {W : World} {o : Option InputId} (x : In (14 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 14 x) (members 14 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalCompoundSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 14 arg).evalWith cc (members 14 arg).entry) q
      (show In (14 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.eval_compound_stepP
      hpre
      (fun q hq => of_post105 (fun x w mid h => ((hcc 105 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post105 W x w) hq))
      (fun q hq => of_post103 (fun x w mid h => ((hcc 103 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post103 W x w) hq))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post15 (fun x w mid h => ((hcc 15 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post15 W x w) hq))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post14 W x w
  exact post_of14 (F := fun arg => (members 14 arg).evalWith cc (members 14 arg).entry) hS run

theorem step15 {W : World} {o : Option InputId} (x : In (15 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 15 x) (members 15 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjectSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 15 arg).evalWith cc (members 15 arg).entry) q
      (show In (15 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.project_stepP
      hpre
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post16 (fun x w mid h => ((hcc 16 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post16 W x w) hq))
      (fun q hq => of_post68 (fun x w mid h => ((hcc 68 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post68 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.never_zero_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post15 W x w
  exact post_of15 (F := fun arg => (members 15 arg).evalWith cc (members 15 arg).entry) hS run

theorem step16 {W : World} {o : Option InputId} (x : In (16 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 16 x) (members 16 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 16 arg).evalWith cc (members 16 arg).entry) q
      (show In (16 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.projection_type_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.decl_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universe_terms_level_eq_src (by assumption) (by assumption) hb)
      (fun q hq => of_post17 (fun x w mid h => ((hcc 17 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post17 W x w) hq))
      q
      hleg
  change Post16 W x w
  exact post_of16 (F := fun arg => (members 16 arg).evalWith cc (members 16 arg).entry) hS run

theorem step17 {W : World} {o : Option InputId} (x : In (17 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 17 x) (members 17 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor
      (fun arg => (members 17 arg).evalWith cc (members 17 arg).entry) q
      (show In (17 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52))) :=
    Layered.Nbe.Physical.projection_type_loop0_stepP
      hpre
      (fun q hq => of_post58 (fun x w mid h => ((hcc 58 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post58 W x w) hq))
      (fun q hq => of_post18 (fun x w mid h => ((hcc 18 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post18 W x w) hq))
      (fun q hq => of_post17 (fun x w mid h => ((hcc 17 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post17 W x w) hq))
      (fun q hq => of_post102 (fun x w mid h => ((hcc 102 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post102 W x w) hq))
      q
      hleg
  change Post17 W x w
  exact post_of17 (F := fun arg => (members 17 arg).evalWith cc (members 17 arg).entry) hS run

theorem step18 {W : World} {o : Option InputId} (x : In (18 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 18 x) (members 18 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : PiApplySpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 18 arg).evalWith cc (members 18 arg).entry) q
      (show In (18 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.pi_apply_stepP
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post18 W x w
  exact post_of18 (F := fun arg => (members 18 arg).evalWith cc (members 18 arg).entry) hS run

theorem step19 {W : World} {o : Option InputId} (x : In (19 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 19 x) (members 19 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InstantiateSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 19 arg).evalWith cc (members 19 arg).entry) q
      (show In (19 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.instantiate_stepP
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      q
      hleg
  change Post19 W x w
  exact post_of19 (F := fun arg => (members 19 arg).evalWith cc (members 19 arg).entry) hS run

theorem step20 {W : World} {o : Option InputId} (x : In (20 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 20 x) (members 20 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 20 arg).evalWith cc (members 20 arg).entry) q
      (show In (20 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.infer_stepP
      hpre
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post33 (fun x w mid h => ((hcc 33 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post33 W x w) hq))
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      (fun q hq => of_post101 (fun x w mid h => ((hcc 101 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post101 W x w) hq))
      (fun q hq => of_post21 (fun x w mid h => ((hcc 21 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post21 W x w) hq))
      (fun q hq => of_post100 (fun x w mid h => ((hcc 100 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post100 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.import_level_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.subst_level_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_level_allowed_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_succ_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.const_levels_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.subst_list_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.check_constant_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.known_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.named_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.fast_key_env_inline_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post20 W x w
  exact post_of20 (F := fun arg => (members 20 arg).evalWith cc (members 20 arg).entry) hS run

theorem step21 {W : World} {o : Option InputId} (x : In (21 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 21 x) (members 21 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor
      (fun arg => (members 21 arg).evalWith cc (members 21 arg).entry) q
      (show In (21 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_c1_stepP
      (fun q hq => of_post22 (fun x w mid h => ((hcc 22 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post22 W x w) hq))
      q
      hleg
  change Post21 W x w
  exact post_of21 (F := fun arg => (members 21 arg).evalWith cc (members 21 arg).entry) hS run

theorem step22 {W : World} {o : Option InputId} (x : In (22 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 22 x) (members 22 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor
      (fun arg => (members 22 arg).evalWith cc (members 22 arg).entry) q
      (show In (22 : Fin 147) from (a1, a2, a3, a4, a5))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_stepP
      hpre
      (by intros; exact KnotSrc.view_peel_apps_from_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_imax_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_extra_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post24 (fun x w mid h => ((hcc 24 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post24 W x w) hq))
      (fun q hq => of_post16 (fun x w mid h => ((hcc 16 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post16 W x w) hq))
      (fun q hq => of_post98 (fun x w mid h => ((hcc 98 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post98 W x w) hq))
      (fun q hq => of_post29 (fun x w mid h => ((hcc 29 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post29 W x w) hq))
      (fun q hq => of_post99 (fun x w mid h => ((hcc 99 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post99 W x w) hq))
      (fun q hq => of_post28 (fun x w mid h => ((hcc 28 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post28 W x w) hq))
      (fun q hq => of_post23 (fun x w mid h => ((hcc 23 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post23 W x w) hq))
      q
      hleg
  change Post22 W x w
  exact post_of22 (F := fun arg => (members 22 arg).evalWith cc (members 22 arg).entry) hS run

theorem step23 {W : World} {o : Option InputId} (x : In (23 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 23 x) (members 23 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundClosure4Spec W (fun a1 a2 => atCursor
      (fun arg => (members 23 arg).evalWith cc (members 23 arg).entry) q
      (show In (23 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c2_stepP
      hpre
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post24 (fun x w mid h => ((hcc 24 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post24 W x w) hq))
      q
      hleg
  change Post23 W x w
  exact post_of23 (F := fun arg => (members 23 arg).evalWith cc (members 23 arg).entry) hS run

theorem step24 {W : World} {o : Option InputId} (x : In (24 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 24 x) (members 24 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 24 arg).evalWith cc (members 24 arg).entry) q
      (show In (24 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.source_sort_level_stepP
      (fun q hq => of_post25 (fun x w mid h => ((hcc 25 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post25 W x w) hq))
      q
      hleg
  change Post24 W x w
  exact post_of24 (F := fun arg => (members 24 arg).evalWith cc (members 24 arg).entry) hS run

theorem step25 {W : World} {o : Option InputId} (x : In (25 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 25 x) (members 25 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SortLevelSpec W (fun a1 a2 => atCursor
      (fun arg => (members 25 arg).evalWith cc (members 25 arg).entry) q
      (show In (25 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.sort_level_stepP
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      q
      hleg
  change Post25 W x w
  exact post_of25 (F := fun arg => (members 25 arg).evalWith cc (members 25 arg).entry) hS run

theorem step26 {W : World} {o : Option InputId} (x : In (26 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 26 x) (members 26 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : WhnfSpec W (fun a1 a2 => atCursor
      (fun arg => (members 26 arg).evalWith cc (members 26 arg).entry) q
      (show In (26 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.whnf_stepP
      (fun q hq => of_post1 (fun x w mid h => ((hcc 1 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post1 W x w) hq))
      (fun q hq => of_post27 (fun x w mid h => ((hcc 27 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post27 W x w) hq))
      q
      hleg
  change Post26 W x w
  exact post_of26 (F := fun arg => (members 26 arg).evalWith cc (members 26 arg).entry) hS run

theorem step27 {W : World} {o : Option InputId} (x : In (27 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 27 x) (members 27 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 27 arg).evalWith cc (members 27 arg).entry) q
      (show In (27 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.observe_whnf_stepP
      (fun q hq => of_post0 (fun x w mid h => ((hcc 0 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post0 W x w) hq))
      (fun q hq => of_post1 (fun x w mid h => ((hcc 1 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post1 W x w) hq))
      q
      hleg
  change Post27 W x w
  exact post_of27 (F := fun arg => (members 27 arg).evalWith cc (members 27 arg).entry) hS run

theorem step28 {W : World} {o : Option InputId} (x : In (28 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 28 x) (members 28 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 28 arg).evalWith cc (members 28 arg).entry) q
      (show In (28 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c1_stepP
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      q
      hleg
  change Post28 W x w
  exact post_of28 (F := fun arg => (members 28 arg).evalWith cc (members 28 arg).entry) hS run

theorem step29 {W : World} {o : Option InputId} (x : In (29 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 29 x) (members 29 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor
      (fun arg => (members 29 arg).evalWith cc (members 29 arg).entry) q
      (show In (29 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_stepP
      hpre
      (by intros; exact KnotSrc.infer_compound_loop1_loop0_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.binds_unused_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post30 (fun x w mid h => ((hcc 30 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post30 W x w) hq))
      (fun q hq => of_post58 (fun x w mid h => ((hcc 58 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post58 W x w) hq))
      (fun q hq => of_post57 (fun x w mid h => ((hcc 57 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post57 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post97 (fun x w mid h => ((hcc 97 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post97 W x w) hq))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post96 (fun x w mid h => ((hcc 96 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post96 W x w) hq))
      (fun q hq => of_post36 (fun x w mid h => ((hcc 36 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post36 W x w) hq))
      (fun q hq => of_post29 (fun x w mid h => ((hcc 29 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post29 W x w) hq))
      q
      hleg
  change Post29 W x w
  exact post_of29 (F := fun arg => (members 29 arg).evalWith cc (members 29 arg).entry) hS run

theorem step30 {W : World} {o : Option InputId} (x : In (30 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 30 x) (members 30 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TyValueSpec W (fun a1 a2 => atCursor
      (fun arg => (members 30 arg).evalWith cc (members 30 arg).entry) q
      (show In (30 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.ty_value_stepP
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      q
      hleg
  change Post30 W x w
  exact post_of30 (F := fun arg => (members 30 arg).evalWith cc (members 30 arg).entry) hS run

theorem step31 {W : World} {o : Option InputId} (x : In (31 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 31 x) (members 31 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalFnSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 31 arg).evalWith cc (members 31 arg).entry) q
      (show In (31 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.eval_stepP
      (fun q hq => of_post11 (fun x w mid h => ((hcc 11 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post11 W x w) hq))
      (fun q hq => of_post32 (fun x w mid h => ((hcc 32 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post32 W x w) hq))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post31 W x w
  exact post_of31 (F := fun arg => (members 31 arg).evalWith cc (members 31 arg).entry) hS run

theorem step32 {W : World} {o : Option InputId} (x : In (32 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 32 x) (members 32 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 32 arg).evalWith cc (members 32 arg).entry) q
      (show In (32 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.eval_leaf_stepP
      (fun q hq => of_post33 (fun x w mid h => ((hcc 33 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post33 W x w) hq))
      (by intros; exact KnotSrc.import_level_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_level_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.contains_decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.constant_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.const_levels_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_list_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.literal_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post32 W x w
  exact post_of32 (F := fun arg => (members 32 arg).evalWith cc (members 32 arg).entry) hS run

theorem step33 {W : World} {o : Option InputId} (x : In (33 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 33 x) (members 33 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LocalSpec W (fun a1 a2 => atCursor
      (fun arg => (members 33 arg).evalWith cc (members 33 arg).entry) q
      (show In (33 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.local_stepP
      (fun q hq => of_post34 (fun x w mid h => ((hcc 34 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post34 W x w) hq))
      q
      hleg
  change Post33 W x w
  exact post_of33 (F := fun arg => (members 33 arg).evalWith cc (members 33 arg).entry) hS run

theorem step34 {W : World} {o : Option InputId} (x : In (34 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 34 x) (members 34 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LocalSpec W (fun a1 a2 => atCursor
      (fun arg => (members 34 arg).evalWith cc (members 34 arg).entry) q
      (show In (34 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.make_local_stepP
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      q
      hleg
  change Post34 W x w
  exact post_of34 (F := fun arg => (members 34 arg).evalWith cc (members 34 arg).entry) hS run

theorem step35 {W : World} {o : Option InputId} (x : In (35 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 35 x) (members 35 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : LamDomainSpec W (fun a1 a2 => atCursor
      (fun arg => (members 35 arg).evalWith cc (members 35 arg).entry) q
      (show In (35 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.lam_domain_stepP
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      q
      hleg
  change Post35 W x w
  exact post_of35 (F := fun arg => (members 35 arg).evalWith cc (members 35 arg).entry) hS run

theorem step36 {W : World} {o : Option InputId} (x : In (36 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 36 x) (members 36 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor
      (fun arg => (members 36 arg).evalWith cc (members 36 arg).entry) q
      (show In (36 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_2_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post10 (fun x w mid h => ((hcc 10 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post10 W x w) hq))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post36 (fun x w mid h => ((hcc 36 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post36 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post36 W x w
  exact post_of36 (F := fun arg => (members 36 arg).evalWith cc (members 36 arg).entry) hS run

theorem step37 {W : World} {o : Option InputId} (x : In (37 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 37 x) (members 37 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 37 arg).evalWith cc (members 37 arg).entry) q
      (show In (37 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_types_stepP
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      q
      hleg
  change Post37 W x w
  exact post_of37 (F := fun arg => (members 37 arg).evalWith cc (members 37 arg).entry) hS run

theorem step38 {W : World} {o : Option InputId} (x : In (38 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 38 x) (members 38 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 38 arg).evalWith cc (members 38 arg).entry) q
      (show In (38 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_fn_stepP
      (fun q hq => of_post39 (fun x w mid h => ((hcc 39 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post39 W x w) hq))
      q
      hleg
  change Post38 W x w
  exact post_of38 (F := fun arg => (members 38 arg).evalWith cc (members 38 arg).entry) hS run

theorem step39 {W : World} {o : Option InputId} (x : In (39 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 39 x) (members 39 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor
      (fun arg => (members 39 arg).evalWith cc (members 39 arg).entry) q
      (show In (39 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) :=
    Layered.Nbe.Physical.PureTrial.conv_loop0_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post40 (fun x w mid h => ((hcc 40 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post40 W x w) hq))
      (fun q hq => of_post39 (fun x w mid h => ((hcc 39 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post39 W x w) hq))
      q
      hleg
  change Post39 W x w
  exact post_of39 (F := fun arg => (members 39 arg).evalWith cc (members 39 arg).entry) hS run

theorem step40 {W : World} {o : Option InputId} (x : In (40 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 40 x) (members 40 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 40 arg).evalWith cc (members 40 arg).entry) q
      (show In (40 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_closure_stepP
      (fun q hq => of_post41 (fun x w mid h => ((hcc 41 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post41 W x w) hq))
      q
      hleg
  change Post40 W x w
  exact post_of40 (F := fun arg => (members 40 arg).evalWith cc (members 40 arg).entry) hS run

theorem step41 {W : World} {o : Option InputId} (x : In (41 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 41 x) (members 41 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 41 arg).evalWith cc (members 41 arg).entry) q
      (show In (41 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_step_stepP
      hpre
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_str_literal_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post64 (fun x w mid h => ((hcc 64 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post64 W x w) hq))
      (fun q hq => of_post93 (fun x w mid h => ((hcc 93 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post93 W x w) hq))
      (fun q hq => of_post83 (fun x w mid h => ((hcc 83 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post83 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post82 (fun x w mid h => ((hcc 82 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post82 W x w) hq))
      (fun q hq => of_post42 (fun x w mid h => ((hcc 42 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post42 W x w) hq))
      q
      hleg
  change Post41 W x w
  exact post_of41 (F := fun arg => (members 41 arg).evalWith cc (members 41 arg).entry) hS run

theorem step42 {W : World} {o : Option InputId} (x : In (42 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 42 x) (members 42 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 42 arg).evalWith cc (members 42 arg).entry) q
      (show In (42 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_cold_stepP
      hpre
      (by intros; exact KnotSrc.nat_constructor_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post73 (fun x w mid h => ((hcc 73 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post73 W x w) hq))
      (fun q hq => of_post71 (fun x w mid h => ((hcc 71 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post71 W x w) hq))
      (fun q hq => of_post68 (fun x w mid h => ((hcc 68 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post68 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post64 (fun x w mid h => ((hcc 64 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post64 W x w) hq))
      (fun q hq => of_post62 (fun x w mid h => ((hcc 62 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post62 W x w) hq))
      (fun q hq => of_post43 (fun x w mid h => ((hcc 43 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post43 W x w) hq))
      q
      hleg
  change Post42 W x w
  exact post_of42 (F := fun arg => (members 42 arg).evalWith cc (members 42 arg).entry) hS run

theorem step43 {W : World} {o : Option InputId} (x : In (43 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 43 x) (members 43 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 43 arg).evalWith cc (members 43 arg).entry) q
      (show In (43 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_unit_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      q
      hleg
  change Post43 W x w
  exact post_of43 (F := fun arg => (members 43 arg).evalWith cc (members 43 arg).entry) hS run

theorem step44 {W : World} {o : Option InputId} (x : In (44 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 44 x) (members 44 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (members 44 arg).evalWith cc (members 44 arg).entry) q
      (show In (44 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.value_type_stepP
      (fun q hq => of_post59 (fun x w mid h => ((hcc 59 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post59 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post45 (fun x w mid h => ((hcc 45 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post45 W x w) hq))
      (fun q hq => of_post49 (fun x w mid h => ((hcc 49 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post49 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_succ_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.known_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.named_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post44 W x w
  exact post_of44 (F := fun arg => (members 44 arg).evalWith cc (members 44 arg).entry) hS run

theorem step45 {W : World} {o : Option InputId} (x : In (45 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 45 x) (members 45 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelSpec W (fun a1 a2 => atCursor
      (fun arg => (members 45 arg).evalWith cc (members 45 arg).entry) q
      (show In (45 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_stepP
      (fun q hq => of_post46 (fun x w mid h => ((hcc 46 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post46 W x w) hq))
      q
      hleg
  change Post45 W x w
  exact post_of45 (F := fun arg => (members 45 arg).evalWith cc (members 45 arg).entry) hS run

theorem step46 {W : World} {o : Option InputId} (x : In (46 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 46 x) (members 46 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 46 arg).evalWith cc (members 46 arg).entry) q
      (show In (46 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_closure_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post48 (fun x w mid h => ((hcc 48 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post48 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post45 (fun x w mid h => ((hcc 45 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post45 W x w) hq))
      (fun q hq => of_post47 (fun x w mid h => ((hcc 47 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post47 W x w) hq))
      (by intros; exact KnotSrc.universes_succ_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_imax_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post46 W x w
  exact post_of46 (F := fun arg => (members 46 arg).evalWith cc (members 46 arg).entry) hS run

theorem step47 {W : World} {o : Option InputId} (x : In (47 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 47 x) (members 47 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 47 arg).evalWith cc (members 47 arg).entry) q
      (show In (47 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.type_level_inner_closure_stepP
      hpre
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post45 (fun x w mid h => ((hcc 45 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post45 W x w) hq))
      q
      hleg
  change Post47 W x w
  exact post_of47 (F := fun arg => (members 47 arg).evalWith cc (members 47 arg).entry) hS run

theorem step48 {W : World} {o : Option InputId} (x : In (48 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 48 x) (members 48 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 48 arg).evalWith cc (members 48 arg).entry) q
      (show In (48 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.value_sort_level_stepP
      (fun q hq => of_post25 (fun x w mid h => ((hcc 25 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post25 W x w) hq))
      q
      hleg
  change Post48 W x w
  exact post_of48 (F := fun arg => (members 48 arg).evalWith cc (members 48 arg).entry) hS run

theorem step49 {W : World} {o : Option InputId} (x : In (49 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 49 x) (members 49 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ValueTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 49 arg).evalWith cc (members 49 arg).entry) q
      (show In (49 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.value_type_closure_stepP
      (fun q hq => of_post50 (fun x w mid h => ((hcc 50 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post50 W x w) hq))
      q
      hleg
  change Post49 W x w
  exact post_of49 (F := fun arg => (members 49 arg).evalWith cc (members 49 arg).entry) hS run

end Layered.Nbe.Physical.Knot
