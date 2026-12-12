import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.BindersEtaUnit
import Layered.Nbe.Physical.CheckedType
import Layered.Nbe.Physical.Congruence
import Layered.Nbe.Physical.Conv
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.Infer
import Layered.Nbe.Physical.Signatures
import Layered.Nbe.Physical.SortProp
import Layered.Nbe.Physical.SpineType
import Layered.Nbe.Physical.StringsNats
import Layered.Nbe.Physical.ValueType

/-! Knot step obligations for members 50..99. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Layered.Nbe.Physical

theorem step50 {W : World} {o : Option InputId} (x : In (50 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 50 x) (members 50 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 50 arg).evalWith cc (members 50 arg).entry) q
      (show In (50 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.spine_type_stepP
      hpre
      (fun q hq => of_post61 (fun x w mid h => ((hcc 61 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post61 W x w) hq))
      (fun q hq => of_post59 (fun x w mid h => ((hcc 59 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post59 W x w) hq))
      (fun q hq => of_post51 (fun x w mid h => ((hcc 51 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post51 W x w) hq))
      q
      hleg
  change Post50 W x w
  exact post_of50 (F := fun arg => (members 50 arg).evalWith cc (members 50 arg).entry) hS run

theorem step51 {W : World} {o : Option InputId} (x : In (51 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 51 x) (members 51 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor
      (fun arg => (members 51 arg).evalWith cc (members 51 arg).entry) q
      (show In (51 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) :=
    Layered.Nbe.Physical.spine_type_loop_stepP
      hpre
      (fun q hq => of_post58 (fun x w mid h => ((hcc 58 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post58 W x w) hq))
      (fun q hq => of_post57 (fun x w mid h => ((hcc 57 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post57 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post18 (fun x w mid h => ((hcc 18 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post18 W x w) hq))
      (fun q hq => of_post30 (fun x w mid h => ((hcc 30 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post30 W x w) hq))
      (fun q hq => of_post51 (fun x w mid h => ((hcc 51 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post51 W x w) hq))
      q
      hleg
  change Post51 W x w
  exact post_of51 (F := fun arg => (members 51 arg).evalWith cc (members 51 arg).entry) hS run

theorem step52 {W : World} {o : Option InputId} (x : In (52 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 52 x) (members 52 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (members 52 arg).evalWith cc (members 52 arg).entry) q
      (show In (52 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_stepP
      (fun q hq => of_post53 (fun x w mid h => ((hcc 53 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post53 W x w) hq))
      q
      hleg
  change Post52 W x w
  exact post_of52 (F := fun arg => (members 52 arg).evalWith cc (members 52 arg).entry) hS run

theorem step53 {W : World} {o : Option InputId} (x : In (53 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 53 x) (members 53 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 53 arg).evalWith cc (members 53 arg).entry) q
      (show In (53 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_closure_stepP
      hpre
      (fun q hq => of_post50 (fun x w mid h => ((hcc 50 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post50 W x w) hq))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post24 (fun x w mid h => ((hcc 24 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post24 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post48 (fun x w mid h => ((hcc 48 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post48 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post56 (fun x w mid h => ((hcc 56 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post56 W x w) hq))
      (fun q hq => of_post55 (fun x w mid h => ((hcc 55 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post55 W x w) hq))
      (fun q hq => of_post54 (fun x w mid h => ((hcc 54 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post54 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_level_allowed_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.universes_imax_src (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.string_type_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post53 W x w
  exact post_of53 (F := fun arg => (members 53 arg).evalWith cc (members 53 arg).entry) hS run

theorem step54 {W : World} {o : Option InputId} (x : In (54 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 54 x) (members 54 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor
      (fun arg => (members 54 arg).evalWith cc (members 54 arg).entry) q
      (show In (54 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc2_stepP
      hpre
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post48 (fun x w mid h => ((hcc 48 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post48 W x w) hq))
      q
      hleg
  change Post54 W x w
  exact post_of54 (F := fun arg => (members 54 arg).evalWith cc (members 54 arg).entry) hS run

theorem step55 {W : World} {o : Option InputId} (x : In (55 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 55 x) (members 55 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor
      (fun arg => (members 55 arg).evalWith cc (members 55 arg).entry) q
      (show In (55 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc1_stepP
      hpre
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post24 (fun x w mid h => ((hcc 24 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post24 W x w) hq))
      q
      hleg
  change Post55 W x w
  exact post_of55 (F := fun arg => (members 55 arg).evalWith cc (members 55 arg).entry) hS run

theorem step56 {W : World} {o : Option InputId} (x : In (56 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 56 x) (members 56 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 56 arg).evalWith cc (members 56 arg).entry) q
      (show In (56 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_type_cc0_stepP
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      q
      hleg
  change Post56 W x w
  exact post_of56 (F := fun arg => (members 56 arg).evalWith cc (members 56 arg).entry) hS run

theorem step57 {W : World} {o : Option InputId} (x : In (57 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 57 x) (members 57 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : PiDomainSpec W (fun a1 a2 => atCursor
      (fun arg => (members 57 arg).evalWith cc (members 57 arg).entry) q
      (show In (57 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.pi_domain_stepP
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      q
      hleg
  change Post57 W x w
  exact post_of57 (F := fun arg => (members 57 arg).evalWith cc (members 57 arg).entry) hS run

theorem step58 {W : World} {o : Option InputId} (x : In (58 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 58 x) (members 58 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TyPiSpec W (fun a1 a2 => atCursor
      (fun arg => (members 58 arg).evalWith cc (members 58 arg).entry) q
      (show In (58 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.ty_pi_stepP
      hpre
      (fun q hq => of_post30 (fun x w mid h => ((hcc 30 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post30 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post58 W x w
  exact post_of58 (F := fun arg => (members 58 arg).evalWith cc (members 58 arg).entry) hS run

theorem step59 {W : World} {o : Option InputId} (x : In (59 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 59 x) (members 59 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : HeadTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (members 59 arg).evalWith cc (members 59 arg).entry) q
      (show In (59 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.head_type_stepP
      hpre
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post16 (fun x w mid h => ((hcc 16 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post16 W x w) hq))
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      q
      hleg
  change Post59 W x w
  exact post_of59 (F := fun arg => (members 59 arg).evalWith cc (members 59 arg).entry) hS run

theorem step60 {W : World} {o : Option InputId} (x : In (60 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 60 x) (members 60 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConstTypeSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 60 arg).evalWith cc (members 60 arg).entry) q
      (show In (60 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.const_type_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universe_arity_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.subst_root_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post60 W x w
  exact post_of60 (F := fun arg => (members 60 arg).evalWith cc (members 60 arg).entry) hS run

theorem step61 {W : World} {o : Option InputId} (x : In (61 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 61 x) (members 61 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckedHeadTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (members 61 arg).evalWith cc (members 61 arg).entry) q
      (show In (61 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.checked_head_type_stepP
      hpre
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post16 (fun x w mid h => ((hcc 16 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post16 W x w) hq))
      (fun q hq => of_post59 (fun x w mid h => ((hcc 59 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post59 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.check_constant_src (by assumption) (by assumption) hb)
      q
      hleg
  change Post61 W x w
  exact post_of61 (F := fun arg => (members 61 arg).evalWith cc (members 61 arg).entry) hS run

theorem step62 {W : World} {o : Option InputId} (x : In (62 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 62 x) (members 62 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 62 arg).evalWith cc (members 62 arg).entry) q
      (show In (62 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_eta_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post63 (fun x w mid h => ((hcc 63 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post63 W x w) hq))
      q
      hleg
  change Post62 W x w
  exact post_of62 (F := fun arg => (members 62 arg).evalWith cc (members 62 arg).entry) hS run

theorem step63 {W : World} {o : Option InputId} (x : In (63 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 63 x) (members 63 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 63 arg).evalWith cc (members 63 arg).entry) q
      (show In (63 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.PureTrial.conv_structure_eta_loop_stepP
      hpre
      (fun q hq => of_post15 (fun x w mid h => ((hcc 15 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post15 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post63 (fun x w mid h => ((hcc 63 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post63 W x w) hq))
      q
      hleg
  change Post63 W x w
  exact post_of63 (F := fun arg => (members 63 arg).evalWith cc (members 63 arg).entry) hS run

theorem step64 {W : World} {o : Option InputId} (x : In (64 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 64 x) (members 64 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 64 arg).evalWith cc (members 64 arg).entry) q
      (show In (64 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_stepP
      (fun q hq => of_post65 (fun x w mid h => ((hcc 65 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post65 W x w) hq))
      q
      hleg
  change Post64 W x w
  exact post_of64 (F := fun arg => (members 64 arg).evalWith cc (members 64 arg).entry) hS run

theorem step65 {W : World} {o : Option InputId} (x : In (65 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 65 x) (members 65 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 65 arg).evalWith cc (members 65 arg).entry) q
      (show In (65 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_closure_stepP
      (fun q hq => of_post66 (fun x w mid h => ((hcc 66 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post66 W x w) hq))
      q
      hleg
  change Post65 W x w
  exact post_of65 (F := fun arg => (members 65 arg).evalWith cc (members 65 arg).entry) hS run

theorem step66 {W : World} {o : Option InputId} (x : In (66 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 66 x) (members 66 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 66 arg).evalWith cc (members 66 arg).entry) q
      (show In (66 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_lambdas_loop_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post67 (fun x w mid h => ((hcc 67 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post67 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post66 (fun x w mid h => ((hcc 66 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post66 W x w) hq))
      q
      hleg
  change Post66 W x w
  exact post_of66 (F := fun arg => (members 66 arg).evalWith cc (members 66 arg).entry) hS run

theorem step67 {W : World} {o : Option InputId} (x : In (67 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 67 x) (members 67 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : BodyTypeSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 67 arg).evalWith cc (members 67 arg).entry) q
      (show In (67 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.body_type_stepP
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      q
      hleg
  change Post67 W x w
  exact post_of67 (F := fun arg => (members 67 arg).evalWith cc (members 67 arg).entry) hS run

theorem step68 {W : World} {o : Option InputId} (x : In (68 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 68 x) (members 68 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringCtorSpec W (fun a1 a2 => atCursor
      (fun arg => (members 68 arg).evalWith cc (members 68 arg).entry) q
      (show In (68 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.string_constructor_stepP
      hpre
      (fun q hq => of_post69 (fun x w mid h => ((hcc 69 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post69 W x w) hq))
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (by intros; exact KnotSrc.string_expansion_supported_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.string_parts_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post68 W x w
  exact post_of68 (F := fun arg => (members 68 arg).evalWith cc (members 68 arg).entry) hS run

theorem step69 {W : World} {o : Option InputId} (x : In (69 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 69 x) (members 69 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringListSpec W (fun a1 a2 => atCursor
      (fun arg => (members 69 arg).evalWith cc (members 69 arg).entry) q
      (show In (69 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.string_list_stepP
      hpre
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post70 (fun x w mid h => ((hcc 70 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post70 W x w) hq))
      (by intros; exact KnotSrc.view_str_literal_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.string_parts_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.named_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post69 W x w
  exact post_of69 (F := fun arg => (members 69 arg).evalWith cc (members 69 arg).entry) hS run

theorem step70 {W : World} {o : Option InputId} (x : In (70 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 70 x) (members 70 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor
      (fun arg => (members 70 arg).evalWith cc (members 70 arg).entry) q
      (show In (70 : Fin 147) from (a1, a2, a3, a4, a5, a6))) :=
    Layered.Nbe.Physical.string_list_loop_stepP
      hpre
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post70 (fun x w mid h => ((hcc 70 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post70 W x w) hq))
      q
      hleg
  change Post70 W x w
  exact post_of70 (F := fun arg => (members 70 arg).evalWith cc (members 70 arg).entry) hS run

theorem step71 {W : World} {o : Option InputId} (x : In (71 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 71 x) (members 71 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvEtaSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 71 arg).evalWith cc (members 71 arg).entry) q
      (show In (71 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_eta_stepP
      hpre
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post72 (fun x w mid h => ((hcc 72 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post72 W x w) hq))
      q
      hleg
  change Post71 W x w
  exact post_of71 (F := fun arg => (members 71 arg).evalWith cc (members 71 arg).entry) hS run

theorem step72 {W : World} {o : Option InputId} (x : In (72 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 72 x) (members 72 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvEtaClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 72 arg).evalWith cc (members 72 arg).entry) q
      (show In (72 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_eta_closure_stepP
      hpre
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post67 (fun x w mid h => ((hcc 67 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post67 W x w) hq))
      (fun q hq => of_post52 (fun x w mid h => ((hcc 52 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post52 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      q
      hleg
  change Post72 W x w
  exact post_of72 (F := fun arg => (members 72 arg).evalWith cc (members 72 arg).entry) hS run

theorem step73 {W : World} {o : Option InputId} (x : In (73 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 73 x) (members 73 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 73 arg).evalWith cc (members 73 arg).entry) q
      (show In (73 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.proof_irrelevant_stepP
      hpre
      (fun q hq => of_post77 (fun x w mid h => ((hcc 77 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post77 W x w) hq))
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      q
      hleg
  change Post73 W x w
  exact post_of73 (F := fun arg => (members 73 arg).evalWith cc (members 73 arg).entry) hS run

theorem step74 {W : World} {o : Option InputId} (x : In (74 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 74 x) (members 74 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeSpec W (fun a1 a2 => atCursor
      (fun arg => (members 74 arg).evalWith cc (members 74 arg).entry) q
      (show In (74 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_stepP
      hpre
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post75 (fun x w mid h => ((hcc 75 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post75 W x w) hq))
      q
      hleg
  change Post74 W x w
  exact post_of74 (F := fun arg => (members 74 arg).evalWith cc (members 74 arg).entry) hS run

theorem step75 {W : World} {o : Option InputId} (x : In (75 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 75 x) (members 75 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 75 arg).evalWith cc (members 75 arg).entry) q
      (show In (75 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_closure_stepP
      hpre
      (fun q hq => of_post44 (fun x w mid h => ((hcc 44 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post44 W x w) hq))
      (fun q hq => of_post48 (fun x w mid h => ((hcc 48 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post48 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post76 (fun x w mid h => ((hcc 76 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post76 W x w) hq))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post75 W x w
  exact post_of75 (F := fun arg => (members 75 arg).evalWith cc (members 75 arg).entry) hS run

theorem step76 {W : World} {o : Option InputId} (x : In (76 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 76 x) (members 76 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 76 arg).evalWith cc (members 76 arg).entry) q
      (show In (76 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.is_prop_type_inner_closure_stepP
      hpre
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post74 (fun x w mid h => ((hcc 74 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post74 W x w) hq))
      q
      hleg
  change Post76 W x w
  exact post_of76 (F := fun arg => (members 76 arg).evalWith cc (members 76 arg).entry) hS run

theorem step77 {W : World} {o : Option InputId} (x : In (77 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 77 x) (members 77 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : StaticProofSpec W (fun a1 a2 => atCursor
      (fun arg => (members 77 arg).evalWith cc (members 77 arg).entry) q
      (show In (77 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.static_proof_stepP
      (fun q hq => of_post78 (fun x w mid h => ((hcc 78 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post78 W x w) hq))
      q
      hleg
  change Post77 W x w
  exact post_of77 (F := fun arg => (members 77 arg).evalWith cc (members 77 arg).entry) hS run

theorem step78 {W : World} {o : Option InputId} (x : In (78 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 78 x) (members 78 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : SignatureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 78 arg).evalWith cc (members 78 arg).entry) q
      (show In (78 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.signature_stepP
      hpre
      (by intros; exact KnotSrc.absent_arguments_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post79 (fun x w mid h => ((hcc 79 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post79 W x w) hq))
      q
      hleg
  change Post78 W x w
  exact post_of78 (F := fun arg => (members 78 arg).evalWith cc (members 78 arg).entry) hS run

theorem step79 {W : World} {o : Option InputId} (x : In (79 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 79 x) (members 79 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : DeclaredSignatureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 79 arg).evalWith cc (members 79 arg).entry) q
      (show In (79 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.declared_signature_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.universes_param_levels_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post60 (fun x w mid h => ((hcc 60 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post60 W x w) hq))
      (fun q hq => of_post80 (fun x w mid h => ((hcc 80 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post80 W x w) hq))
      q
      hleg
  change Post79 W x w
  exact post_of79 (F := fun arg => (members 79 arg).evalWith cc (members 79 arg).entry) hS run

theorem step80 {W : World} {o : Option InputId} (x : In (80 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 80 x) (members 80 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 80 arg).evalWith cc (members 80 arg).entry) q
      (show In (80 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.telescope_signature_stepP
      hpre
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post45 (fun x w mid h => ((hcc 45 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post45 W x w) hq))
      (fun q hq => of_post26 (fun x w mid h => ((hcc 26 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post26 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post81 (fun x w mid h => ((hcc 81 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post81 W x w) hq))
      q
      hleg
  change Post80 W x w
  exact post_of80 (F := fun arg => (members 80 arg).evalWith cc (members 80 arg).entry) hS run

theorem step81 {W : World} {o : Option InputId} (x : In (81 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 81 x) (members 81 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 81 arg).evalWith cc (members 81 arg).entry) q
      (show In (81 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.telescope_signature_closure_stepP
      hpre
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post80 (fun x w mid h => ((hcc 80 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post80 W x w) hq))
      q
      hleg
  change Post81 W x w
  exact post_of81 (F := fun arg => (members 81 arg).evalWith cc (members 81 arg).entry) hS run

theorem step82 {W : World} {o : Option InputId} (x : In (82 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 82 x) (members 82 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 82 arg).evalWith cc (members 82 arg).entry) q
      (show In (82 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_delta_stepP
      hpre
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post3 (fun x w mid h => ((hcc 3 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post3 W x w) hq))
      (fun q hq => of_post87 (fun x w mid h => ((hcc 87 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post87 W x w) hq))
      (fun q hq => of_post85 (fun x w mid h => ((hcc 85 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post85 W x w) hq))
      (fun q hq => of_post73 (fun x w mid h => ((hcc 73 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post73 W x w) hq))
      (fun q hq => of_post83 (fun x w mid h => ((hcc 83 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post83 W x w) hq))
      (fun q hq => of_post42 (fun x w mid h => ((hcc 42 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post42 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      q
      hleg
  change Post82 W x w
  exact post_of82 (F := fun arg => (members 82 arg).evalWith cc (members 82 arg).entry) hS run

theorem step83 {W : World} {o : Option InputId} (x : In (83 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 83 x) (members 83 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 83 arg).evalWith cc (members 83 arg).entry) q
      (show In (83 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_spines_stepP
      hpre
      (fun q hq => of_post78 (fun x w mid h => ((hcc 78 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post78 W x w) hq))
      (fun q hq => of_post84 (fun x w mid h => ((hcc 84 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post84 W x w) hq))
      q
      hleg
  change Post83 W x w
  exact post_of83 (F := fun arg => (members 83 arg).evalWith cc (members 83 arg).entry) hS run

theorem step84 {W : World} {o : Option InputId} (x : In (84 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 84 x) (members 84 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor
      (fun arg => (members 84 arg).evalWith cc (members 84 arg).entry) q
      (show In (84 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) :=
    Layered.Nbe.Physical.PureTrial.conv_spines_loop_stepP
      hpre
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post84 (fun x w mid h => ((hcc 84 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post84 W x w) hq))
      q
      hleg
  change Post84 W x w
  exact post_of84 (F := fun arg => (members 84 arg).evalWith cc (members 84 arg).entry) hS run

theorem step85 {W : World} {o : Option InputId} (x : In (85 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 85 x) (members 85 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 85 arg).evalWith cc (members 85 arg).entry) q
      (show In (85 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.probe_spines_stepP
      hpre
      (fun q hq => of_post83 (fun x w mid h => ((hcc 83 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post83 W x w) hq))
      (fun q hq => of_post78 (fun x w mid h => ((hcc 78 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post78 W x w) hq))
      (fun q hq => of_post86 (fun x w mid h => ((hcc 86 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post86 W x w) hq))
      q
      hleg
  change Post85 W x w
  exact post_of85 (F := fun arg => (members 85 arg).evalWith cc (members 85 arg).entry) hS run

theorem step86 {W : World} {o : Option InputId} (x : In (86 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 86 x) (members 86 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor
      (fun arg => (members 86 arg).evalWith cc (members 86 arg).entry) q
      (show In (86 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19))) :=
    Layered.Nbe.Physical.PureTrial.probe_spines_loop_stepP
      hpre
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post86 (fun x w mid h => ((hcc 86 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post86 W x w) hq))
      q
      hleg
  change Post86 W x w
  exact post_of86 (F := fun arg => (members 86 arg).evalWith cc (members 86 arg).entry) hS run

theorem step87 {W : World} {o : Option InputId} (x : In (87 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 87 x) (members 87 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 87 arg).evalWith cc (members 87 arg).entry) q
      (show In (87 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_fn_stepP
      hpre
      (fun q hq => of_post88 (fun x w mid h => ((hcc 88 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post88 W x w) hq))
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post87 W x w
  exact post_of87 (F := fun arg => (members 87 arg).evalWith cc (members 87 arg).entry) hS run

theorem step88 {W : World} {o : Option InputId} (x : In (88 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 88 x) (members 88 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 88 arg).evalWith cc (members 88 arg).entry) q
      (show In (88 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_step_stepP
      hpre
      (fun q hq => of_post87 (fun x w mid h => ((hcc 87 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post87 W x w) hq))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post89 (fun x w mid h => ((hcc 89 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post89 W x w) hq))
      (fun q hq => of_post92 (fun x w mid h => ((hcc 92 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post92 W x w) hq))
      (by intros; exact KnotSrc.same_head_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.level_eq_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post88 W x w
  exact post_of88 (F := fun arg => (members 88 arg).evalWith cc (members 88 arg).entry) hS run

theorem step89 {W : World} {o : Option InputId} (x : In (89 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 89 x) (members 89 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 89 arg).evalWith cc (members 89 arg).entry) q
      (show In (89 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.under01Boolcongruent_stepclosure_stepP
      (fun q hq => of_post90 (fun x w mid h => ((hcc 90 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post90 W x w) hq))
      q
      hleg
  change Post89 W x w
  exact post_of89 (F := fun arg => (members 89 arg).evalWith cc (members 89 arg).entry) hS run

theorem step90 {W : World} {o : Option InputId} (x : In (90 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 90 x) (members 90 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentStepClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 90 arg).evalWith cc (members 90 arg).entry) q
      (show In (90 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.congruent_step_closure_stepP
      hpre
      (fun q hq => of_post8 (fun x w mid h => ((hcc 8 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post8 W x w) hq))
      (fun q hq => of_post91 (fun x w mid h => ((hcc 91 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post91 W x w) hq))
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post87 (fun x w mid h => ((hcc 87 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post87 W x w) hq))
      q
      hleg
  change Post90 W x w
  exact post_of90 (F := fun arg => (members 90 arg).evalWith cc (members 90 arg).entry) hS run

theorem step91 {W : World} {o : Option InputId} (x : In (91 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 91 x) (members 91 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 91 arg).evalWith cc (members 91 arg).entry) q
      (show In (91 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.congruent_body_stepP
      hpre
      (fun q hq => of_post88 (fun x w mid h => ((hcc 88 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post88 W x w) hq))
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      q
      hleg
  change Post91 W x w
  exact post_of91 (F := fun arg => (members 91 arg).evalWith cc (members 91 arg).entry) hS run

theorem step92 {W : World} {o : Option InputId} (x : In (92 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 92 x) (members 92 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor
      (fun arg => (members 92 arg).evalWith cc (members 92 arg).entry) q
      (show In (92 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) :=
    Layered.Nbe.Physical.congruent_step_loop_stepP
      hpre
      (fun q hq => of_post87 (fun x w mid h => ((hcc 87 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post87 W x w) hq))
      (fun q hq => of_post92 (fun x w mid h => ((hcc 92 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post92 W x w) hq))
      q
      hleg
  change Post92 W x w
  exact post_of92 (F := fun arg => (members 92 arg).evalWith cc (members 92 arg).entry) hS run

theorem step93 {W : World} {o : Option InputId} (x : In (93 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 93 x) (members 93 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (members 93 arg).evalWith cc (members 93 arg).entry) q
      (show In (93 : Fin 147) from (a1, a2, a3))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_stepP
      (fun q hq => of_post94 (fun x w mid h => ((hcc 94 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post94 W x w) hq))
      q
      hleg
  change Post93 W x w
  exact post_of93 (F := fun arg => (members 93 arg).evalWith cc (members 93 arg).entry) hS run

theorem step94 {W : World} {o : Option InputId} (x : In (94 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 94 x) (members 94 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 94 arg).evalWith cc (members 94 arg).entry) q
      (show In (94 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_closure_stepP
      (fun q hq => of_post95 (fun x w mid h => ((hcc 95 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post95 W x w) hq))
      q
      hleg
  change Post94 W x w
  exact post_of94 (F := fun arg => (members 94 arg).evalWith cc (members 94 arg).entry) hS run

theorem step95 {W : World} {o : Option InputId} (x : In (95 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 95 x) (members 95 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor
      (fun arg => (members 95 arg).evalWith cc (members 95 arg).entry) q
      (show In (95 : Fin 147) from (a1, a2, a3, a4))) :=
    Layered.Nbe.Physical.PureTrial.conv_pis_loop_stepP
      hpre
      (by intros; exact KnotSrc.same_closure_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.binds_unused_src (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post35 (fun x w mid h => ((hcc 35 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post35 W x w) hq))
      (fun q hq => of_post38 (fun x w mid h => ((hcc 38 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post38 W x w) hq))
      (fun q hq => of_post19 (fun x w mid h => ((hcc 19 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post19 W x w) hq))
      (fun q hq => of_post95 (fun x w mid h => ((hcc 95 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post95 W x w) hq))
      q
      hleg
  change Post95 W x w
  exact post_of95 (F := fun arg => (members 95 arg).evalWith cc (members 95 arg).entry) hS run

theorem step96 {W : World} {o : Option InputId} (x : In (96 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 96 x) (members 96 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor
      (fun arg => (members 96 arg).evalWith cc (members 96 arg).entry) q
      (show In (96 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop1_1_stepP
      hpre
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post9 (fun x w mid h => ((hcc 9 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post9 W x w) hq))
      (fun q hq => of_post10 (fun x w mid h => ((hcc 10 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post10 W x w) hq))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      (fun q hq => of_post96 (fun x w mid h => ((hcc 96 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post96 W x w) hq))
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) hb)
      (by intros; rename_i hb; obtain ⟨_, hb⟩ := of_bodyAt hb; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) hb)
      q
      hleg
  change Post96 W x w
  exact post_of96 (F := fun arg => (members 96 arg).evalWith cc (members 96 arg).entry) hS run

theorem step97 {W : World} {o : Option InputId} (x : In (97 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 97 x) (members 97 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor
      (fun arg => (members 97 arg).evalWith cc (members 97 arg).entry) q
      (show In (97 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7))) :=
    Layered.Nbe.Physical.PureTrial.check_argument_stepP
      hpre
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post37 (fun x w mid h => ((hcc 37 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post37 W x w) hq))
      q
      hleg
  change Post97 W x w
  exact post_of97 (F := fun arg => (members 97 arg).evalWith cc (members 97 arg).entry) hS run

theorem step98 {W : World} {o : Option InputId} (x : In (98 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 98 x) (members 98 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor
      (fun arg => (members 98 arg).evalWith cc (members 98 arg).entry) q
      (show In (98 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_loop0_stepP
      hpre
      (by intros; exact KnotSrc.view_mask_src (by assumption) (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_packed_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post31 (fun x w mid h => ((hcc 31 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post31 W x w) hq))
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      (fun q hq => of_post98 (fun x w mid h => ((hcc 98 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post98 W x w) hq))
      q
      hleg
  change Post98 W x w
  exact post_of98 (F := fun arg => (members 98 arg).evalWith cc (members 98 arg).entry) hS run

theorem step99 {W : World} {o : Option InputId} (x : In (99 : Fin 147)) :
    MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o 99 x) (members 99 x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (members 99 arg).evalWith cc (members 99 arg).entry) q
      (show In (99 : Fin 147) from (a1, a2))) :=
    Layered.Nbe.Physical.PureTrial.infer_compound_c_stepP
      (fun q hq => of_post20 (fun x w mid h => ((hcc 20 x q w mid h).2 : AllReplies (LegalReply pureClosures o) q → Post20 W x w) hq))
      q
      hleg
  change Post99 W x w
  exact post_of99 (F := fun arg => (members 99 arg).evalWith cc (members 99 arg).entry) hS run

end Layered.Nbe.Physical.Knot
