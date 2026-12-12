import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0

/-! The evaluator group's knot on the twin: each of the 147 members' contract is its `Proof.Core` field's spec read
pointwise (one input, one returning value), and `Body.mutual_spec` gives every member's run its contract from the
members' step obligations. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Layered.Nbe.Physical

abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
noncomputable abbrev members := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

/-- The function returning `w` at `x` and diverging elsewhere: a spec read at one call. -/
noncomputable def point {A B : Type} (x : A) (w : B) (a : A) : Result B := by
  classical
  exact if a = x then ok w else .div

theorem point_ok {A B : Type} {x a : A} {w b : B} (h : point x w a = ok b) : a = x ∧ b = w := by
  unfold point at h
  split at h
  · exact ⟨‹_›, (Result.ok_injective h).symm⟩
  · exact absurd h (by simp)

theorem point_self {A B : Type} (x : A) (w : B) : point x w x = ok w := by
  unfold point; simp


/-- Member 0 (`Kernel.nbe.reduction.Engine.scoped_whnf`): `NeutralWhnfSpec` at one call. -/
def Post0 (W : World) (x : In (0 : Fin 147)) (w : Out (0 : Fin 147)) : Prop :=
  NeutralWhnfSpec W (fun a1 a2 => point x w (show In (0 : Fin 147) from (a1, a2)))

theorem post_of0 {W : World} {F : In (0 : Fin 147) → Core pureSignature (Out (0 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (0 : Fin 147)} {w : Out (0 : Fin 147)}
    (hS : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In (0 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post0 W x w := by
  unfold Post0 NeutralWhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post0 {W : World} {F : In (0 : Fin 147) → Core pureSignature (Out (0 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post0 W x w) : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In (0 : Fin 147) from (a1, a2))) := by
  unfold NeutralWhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post0 W _ _ := h _ _ _ hF
  unfold Post0 NeutralWhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 1 (`whnf_walk`): `NeutralWhnfSpec` at one call. -/
def Post1 (W : World) (x : In (1 : Fin 147)) (w : Out (1 : Fin 147)) : Prop :=
  NeutralWhnfSpec W (fun a1 a2 => point x w (show In (1 : Fin 147) from (a1, a2)))

theorem post_of1 {W : World} {F : In (1 : Fin 147) → Core pureSignature (Out (1 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (1 : Fin 147)} {w : Out (1 : Fin 147)}
    (hS : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In (1 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post1 W x w := by
  unfold Post1 NeutralWhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post1 {W : World} {F : In (1 : Fin 147) → Core pureSignature (Out (1 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post1 W x w) : NeutralWhnfSpec W (fun a1 a2 => atCursor F q (show In (1 : Fin 147) from (a1, a2))) := by
  unfold NeutralWhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post1 W _ _ := h _ _ _ hF
  unfold Post1 NeutralWhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 2 (`whnf_walk_loop0`): `WhnfWalkLoop0Spec` at one call. -/
def Post2 (W : World) (x : In (2 : Fin 147)) (w : Out (2 : Fin 147)) : Prop :=
  WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (2 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of2 {W : World} {F : In (2 : Fin 147) → Core pureSignature (Out (2 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (2 : Fin 147)} {w : Out (2 : Fin 147)}
    (hS : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (2 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post2 W x w := by
  unfold Post2 WhnfWalkLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post2 {W : World} {F : In (2 : Fin 147) → Core pureSignature (Out (2 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post2 W x w) : WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (2 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold WhnfWalkLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post2 W _ _ := h _ _ _ hF
  unfold Post2 WhnfWalkLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 3 (`step`): `StepSpec` at one call. -/
def Post3 (W : World) (x : In (3 : Fin 147)) (w : Out (3 : Fin 147)) : Prop :=
  StepSpec W (fun a1 a2 a3 => point x w (show In (3 : Fin 147) from (a1, a2, a3)))

theorem post_of3 {W : World} {F : In (3 : Fin 147) → Core pureSignature (Out (3 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (3 : Fin 147)} {w : Out (3 : Fin 147)}
    (hS : StepSpec W (fun a1 a2 a3 => atCursor F q (show In (3 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post3 W x w := by
  unfold Post3 StepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post3 {W : World} {F : In (3 : Fin 147) → Core pureSignature (Out (3 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post3 W x w) : StepSpec W (fun a1 a2 a3 => atCursor F q (show In (3 : Fin 147) from (a1, a2, a3))) := by
  unfold StepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post3 W _ _ := h _ _ _ hF
  unfold Post3 StepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 4 (`step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once`): `StepClosureSpec` at one call. -/
def Post4 (W : World) (x : In (4 : Fin 147)) (w : Out (4 : Fin 147)) : Prop :=
  StepClosureSpec W (fun a1 a2 => point x w (show In (4 : Fin 147) from (a1, a2)))

theorem post_of4 {W : World} {F : In (4 : Fin 147) → Core pureSignature (Out (4 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (4 : Fin 147)} {w : Out (4 : Fin 147)}
    (hS : StepClosureSpec W (fun a1 a2 => atCursor F q (show In (4 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post4 W x w := by
  unfold Post4 StepClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post4 {W : World} {F : In (4 : Fin 147) → Core pureSignature (Out (4 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post4 W x w) : StepClosureSpec W (fun a1 a2 => atCursor F q (show In (4 : Fin 147) from (a1, a2))) := by
  unfold StepClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post4 W _ _ := h _ _ _ hF
  unfold Post4 StepClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 5 (`quot`): `QuotSpec` at one call. -/
def Post5 (W : World) (x : In (5 : Fin 147)) (w : Out (5 : Fin 147)) : Prop :=
  QuotSpec W (fun a1 a2 a3 a4 => point x w (show In (5 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of5 {W : World} {F : In (5 : Fin 147) → Core pureSignature (Out (5 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (5 : Fin 147)} {w : Out (5 : Fin 147)}
    (hS : QuotSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (5 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post5 W x w := by
  unfold Post5 QuotSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post5 {W : World} {F : In (5 : Fin 147) → Core pureSignature (Out (5 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post5 W x w) : QuotSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (5 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold QuotSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post5 W _ _ := h _ _ _ hF
  unfold Post5 QuotSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 6 (`apply_many`): `ApplyManySpec` at one call. -/
def Post6 (W : World) (x : In (6 : Fin 147)) (w : Out (6 : Fin 147)) : Prop :=
  ApplyManySpec W (fun a1 a2 a3 => point x w (show In (6 : Fin 147) from (a1, a2, a3)))

theorem post_of6 {W : World} {F : In (6 : Fin 147) → Core pureSignature (Out (6 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (6 : Fin 147)} {w : Out (6 : Fin 147)}
    (hS : ApplyManySpec W (fun a1 a2 a3 => atCursor F q (show In (6 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post6 W x w := by
  unfold Post6 ApplyManySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post6 {W : World} {F : In (6 : Fin 147) → Core pureSignature (Out (6 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post6 W x w) : ApplyManySpec W (fun a1 a2 a3 => atCursor F q (show In (6 : Fin 147) from (a1, a2, a3))) := by
  unfold ApplyManySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post6 W _ _ := h _ _ _ hF
  unfold Post6 ApplyManySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 7 (`apply_many_loop0`): `ApplyManyLoopSpec` at one call. -/
def Post7 (W : World) (x : In (7 : Fin 147)) (w : Out (7 : Fin 147)) : Prop :=
  ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (7 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of7 {W : World} {F : In (7 : Fin 147) → Core pureSignature (Out (7 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (7 : Fin 147)} {w : Out (7 : Fin 147)}
    (hS : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (7 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post7 W x w := by
  unfold Post7 ApplyManyLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post7 {W : World} {F : In (7 : Fin 147) → Core pureSignature (Out (7 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post7 W x w) : ApplyManyLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (7 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold ApplyManyLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post7 W _ _ := h _ _ _ hF
  unfold Post7 ApplyManyLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 8 (`apply`): `ApplySpec` at one call. -/
def Post8 (W : World) (x : In (8 : Fin 147)) (w : Out (8 : Fin 147)) : Prop :=
  ApplySpec W (fun a1 a2 a3 => point x w (show In (8 : Fin 147) from (a1, a2, a3)))

theorem post_of8 {W : World} {F : In (8 : Fin 147) → Core pureSignature (Out (8 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (8 : Fin 147)} {w : Out (8 : Fin 147)}
    (hS : ApplySpec W (fun a1 a2 a3 => atCursor F q (show In (8 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post8 W x w := by
  unfold Post8 ApplySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post8 {W : World} {F : In (8 : Fin 147) → Core pureSignature (Out (8 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post8 W x w) : ApplySpec W (fun a1 a2 a3 => atCursor F q (show In (8 : Fin 147) from (a1, a2, a3))) := by
  unfold ApplySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post8 W _ _ := h _ _ _ hF
  unfold Post8 ApplySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 9 (`eval_under_args`): `EvalUnderArgsSpec` at one call. -/
def Post9 (W : World) (x : In (9 : Fin 147)) (w : Out (9 : Fin 147)) : Prop :=
  EvalUnderArgsSpec W (fun a1 a2 a3 a4 => point x w (show In (9 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of9 {W : World} {F : In (9 : Fin 147) → Core pureSignature (Out (9 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (9 : Fin 147)} {w : Out (9 : Fin 147)}
    (hS : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (9 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post9 W x w := by
  unfold Post9 EvalUnderArgsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post9 {W : World} {F : In (9 : Fin 147) → Core pureSignature (Out (9 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post9 W x w) : EvalUnderArgsSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (9 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalUnderArgsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post9 W _ _ := h _ _ _ hF
  unfold Post9 EvalUnderArgsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 10 (`eval_under_args_mut`): `EvalUnderArgsMutSpec` at one call. -/
def Post10 (W : World) (x : In (10 : Fin 147)) (w : Out (10 : Fin 147)) : Prop :=
  EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => point x w (show In (10 : Fin 147) from (a1, a2, a3, a4, a5)))

theorem post_of10 {W : World} {F : In (10 : Fin 147) → Core pureSignature (Out (10 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (10 : Fin 147)} {w : Out (10 : Fin 147)}
    (hS : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (10 : Fin 147) from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post10 W x w := by
  unfold Post10 EvalUnderArgsMutSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post10 {W : World} {F : In (10 : Fin 147) → Core pureSignature (Out (10 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post10 W x w) : EvalUnderArgsMutSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (10 : Fin 147) from (a1, a2, a3, a4, a5))) := by
  unfold EvalUnderArgsMutSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post10 W _ _ := h _ _ _ hF
  unfold Post10 EvalUnderArgsMutSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 11 (`eval_memo`): `EvalPackedSpec` at one call. -/
def Post11 (W : World) (x : In (11 : Fin 147)) (w : Out (11 : Fin 147)) : Prop :=
  EvalPackedSpec W (fun a1 a2 a3 a4 => point x w (show In (11 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of11 {W : World} {F : In (11 : Fin 147) → Core pureSignature (Out (11 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (11 : Fin 147)} {w : Out (11 : Fin 147)}
    (hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (11 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post11 W x w := by
  unfold Post11 EvalPackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post11 {W : World} {F : In (11 : Fin 147) → Core pureSignature (Out (11 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post11 W x w) : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (11 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalPackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post11 W _ _ := h _ _ _ hF
  unfold Post11 EvalPackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 12 (`eval_memo_keyed`): `ScopedEvalSpec` at one call. -/
def Post12 (W : World) (x : In (12 : Fin 147)) (w : Out (12 : Fin 147)) : Prop :=
  ScopedEvalSpec W (fun a1 a2 a3 a4 => point x w (show In (12 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of12 {W : World} {F : In (12 : Fin 147) → Core pureSignature (Out (12 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (12 : Fin 147)} {w : Out (12 : Fin 147)}
    (hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (12 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post12 W x w := by
  unfold Post12 ScopedEvalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post12 {W : World} {F : In (12 : Fin 147) → Core pureSignature (Out (12 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post12 W x w) : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (12 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ScopedEvalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post12 W _ _ := h _ _ _ hF
  unfold Post12 ScopedEvalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 13 (`eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once`): `EvalClosurePackedSpec` at one call. -/
def Post13 (W : World) (x : In (13 : Fin 147)) (w : Out (13 : Fin 147)) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In (13 : Fin 147) from (a1, a2)))

theorem post_of13 {W : World} {F : In (13 : Fin 147) → Core pureSignature (Out (13 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (13 : Fin 147)} {w : Out (13 : Fin 147)}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (13 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post13 W x w := by
  unfold Post13 EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post13 {W : World} {F : In (13 : Fin 147) → Core pureSignature (Out (13 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post13 W x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (13 : Fin 147) from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post13 W _ _ := h _ _ _ hF
  unfold Post13 EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 14 (`eval_compound`): `EvalCompoundSpec` at one call. -/
def Post14 (W : World) (x : In (14 : Fin 147)) (w : Out (14 : Fin 147)) : Prop :=
  EvalCompoundSpec W (fun a1 a2 a3 => point x w (show In (14 : Fin 147) from (a1, a2, a3)))

theorem post_of14 {W : World} {F : In (14 : Fin 147) → Core pureSignature (Out (14 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (14 : Fin 147)} {w : Out (14 : Fin 147)}
    (hS : EvalCompoundSpec W (fun a1 a2 a3 => atCursor F q (show In (14 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post14 W x w := by
  unfold Post14 EvalCompoundSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post14 {W : World} {F : In (14 : Fin 147) → Core pureSignature (Out (14 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post14 W x w) : EvalCompoundSpec W (fun a1 a2 a3 => atCursor F q (show In (14 : Fin 147) from (a1, a2, a3))) := by
  unfold EvalCompoundSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post14 W _ _ := h _ _ _ hF
  unfold Post14 EvalCompoundSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 15 (`project`): `ProjectSpec` at one call. -/
def Post15 (W : World) (x : In (15 : Fin 147)) (w : Out (15 : Fin 147)) : Prop :=
  ProjectSpec W (fun a1 a2 a3 a4 => point x w (show In (15 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of15 {W : World} {F : In (15 : Fin 147) → Core pureSignature (Out (15 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (15 : Fin 147)} {w : Out (15 : Fin 147)}
    (hS : ProjectSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (15 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post15 W x w := by
  unfold Post15 ProjectSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post15 {W : World} {F : In (15 : Fin 147) → Core pureSignature (Out (15 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post15 W x w) : ProjectSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (15 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ProjectSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post15 W _ _ := h _ _ _ hF
  unfold Post15 ProjectSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 16 (`projection_type`): `ProjTypeSpec` at one call. -/
def Post16 (W : World) (x : In (16 : Fin 147)) (w : Out (16 : Fin 147)) : Prop :=
  ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (16 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of16 {W : World} {F : In (16 : Fin 147) → Core pureSignature (Out (16 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (16 : Fin 147)} {w : Out (16 : Fin 147)}
    (hS : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (16 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post16 W x w := by
  unfold Post16 ProjTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post16 {W : World} {F : In (16 : Fin 147) → Core pureSignature (Out (16 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post16 W x w) : ProjTypeSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (16 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold ProjTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post16 W _ _ := h _ _ _ hF
  unfold Post16 ProjTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 17 (`projection_type_loop0`): `ProjTypeLoop0Spec` at one call. -/
def Post17 (W : World) (x : In (17 : Fin 147)) (w : Out (17 : Fin 147)) : Prop :=
  ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => point x w (show In (17 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52)))

theorem post_of17 {W : World} {F : In (17 : Fin 147) → Core pureSignature (Out (17 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (17 : Fin 147)} {w : Out (17 : Fin 147)}
    (hS : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor F q (show In (17 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52)))) (hF : F x q = ok (w, mid)) : Post17 W x w := by
  unfold Post17 ProjTypeLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post17 {W : World} {F : In (17 : Fin 147) → Core pureSignature (Out (17 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post17 W x w) : ProjTypeLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 => atCursor F q (show In (17 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52))) := by
  unfold ProjTypeLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post17 W _ _ := h _ _ _ hF
  unfold Post17 ProjTypeLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 18 (`pi_apply`): `PiApplySpec` at one call. -/
def Post18 (W : World) (x : In (18 : Fin 147)) (w : Out (18 : Fin 147)) : Prop :=
  PiApplySpec W (fun a1 a2 a3 => point x w (show In (18 : Fin 147) from (a1, a2, a3)))

theorem post_of18 {W : World} {F : In (18 : Fin 147) → Core pureSignature (Out (18 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (18 : Fin 147)} {w : Out (18 : Fin 147)}
    (hS : PiApplySpec W (fun a1 a2 a3 => atCursor F q (show In (18 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post18 W x w := by
  unfold Post18 PiApplySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post18 {W : World} {F : In (18 : Fin 147) → Core pureSignature (Out (18 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post18 W x w) : PiApplySpec W (fun a1 a2 a3 => atCursor F q (show In (18 : Fin 147) from (a1, a2, a3))) := by
  unfold PiApplySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post18 W _ _ := h _ _ _ hF
  unfold Post18 PiApplySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 19 (`instantiate`): `InstantiateSpec` at one call. -/
def Post19 (W : World) (x : In (19 : Fin 147)) (w : Out (19 : Fin 147)) : Prop :=
  InstantiateSpec W (fun a1 a2 a3 => point x w (show In (19 : Fin 147) from (a1, a2, a3)))

theorem post_of19 {W : World} {F : In (19 : Fin 147) → Core pureSignature (Out (19 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (19 : Fin 147)} {w : Out (19 : Fin 147)}
    (hS : InstantiateSpec W (fun a1 a2 a3 => atCursor F q (show In (19 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post19 W x w := by
  unfold Post19 InstantiateSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post19 {W : World} {F : In (19 : Fin 147) → Core pureSignature (Out (19 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post19 W x w) : InstantiateSpec W (fun a1 a2 a3 => atCursor F q (show In (19 : Fin 147) from (a1, a2, a3))) := by
  unfold InstantiateSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post19 W _ _ := h _ _ _ hF
  unfold Post19 InstantiateSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 20 (`infer`): `InferSpec` at one call. -/
def Post20 (W : World) (x : In (20 : Fin 147)) (w : Out (20 : Fin 147)) : Prop :=
  InferSpec W (fun a1 a2 a3 a4 => point x w (show In (20 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of20 {W : World} {F : In (20 : Fin 147) → Core pureSignature (Out (20 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (20 : Fin 147)} {w : Out (20 : Fin 147)}
    (hS : InferSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (20 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post20 W x w := by
  unfold Post20 InferSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post20 {W : World} {F : In (20 : Fin 147) → Core pureSignature (Out (20 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post20 W x w) : InferSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (20 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold InferSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post20 W _ _ := h _ _ _ hF
  unfold Post20 InferSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 21 (`infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once`): `InferCompoundClosureFnSpec` at one call. -/
def Post21 (W : World) (x : In (21 : Fin 147)) (w : Out (21 : Fin 147)) : Prop :=
  InferCompoundClosureFnSpec W (fun a1 a2 => point x w (show In (21 : Fin 147) from (a1, a2)))

theorem post_of21 {W : World} {F : In (21 : Fin 147) → Core pureSignature (Out (21 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (21 : Fin 147)} {w : Out (21 : Fin 147)}
    (hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In (21 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post21 W x w := by
  unfold Post21 InferCompoundClosureFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post21 {W : World} {F : In (21 : Fin 147) → Core pureSignature (Out (21 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post21 W x w) : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In (21 : Fin 147) from (a1, a2))) := by
  unfold InferCompoundClosureFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post21 W _ _ := h _ _ _ hF
  unfold Post21 InferCompoundClosureFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 22 (`infer_compound`): `InferCompoundSpec` at one call. -/
def Post22 (W : World) (x : In (22 : Fin 147)) (w : Out (22 : Fin 147)) : Prop :=
  InferCompoundSpec W (fun a1 a2 a3 a4 a5 => point x w (show In (22 : Fin 147) from (a1, a2, a3, a4, a5)))

theorem post_of22 {W : World} {F : In (22 : Fin 147) → Core pureSignature (Out (22 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (22 : Fin 147)} {w : Out (22 : Fin 147)}
    (hS : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (22 : Fin 147) from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post22 W x w := by
  unfold Post22 InferCompoundSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post22 {W : World} {F : In (22 : Fin 147) → Core pureSignature (Out (22 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post22 W x w) : InferCompoundSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (22 : Fin 147) from (a1, a2, a3, a4, a5))) := by
  unfold InferCompoundSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post22 W _ _ := h _ _ _ hF
  unfold Post22 InferCompoundSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 23 (`infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once`): `InferCompoundClosure4Spec` at one call. -/
def Post23 (W : World) (x : In (23 : Fin 147)) (w : Out (23 : Fin 147)) : Prop :=
  InferCompoundClosure4Spec W (fun a1 a2 => point x w (show In (23 : Fin 147) from (a1, a2)))

theorem post_of23 {W : World} {F : In (23 : Fin 147) → Core pureSignature (Out (23 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (23 : Fin 147)} {w : Out (23 : Fin 147)}
    (hS : InferCompoundClosure4Spec W (fun a1 a2 => atCursor F q (show In (23 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post23 W x w := by
  unfold Post23 InferCompoundClosure4Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post23 {W : World} {F : In (23 : Fin 147) → Core pureSignature (Out (23 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post23 W x w) : InferCompoundClosure4Spec W (fun a1 a2 => atCursor F q (show In (23 : Fin 147) from (a1, a2))) := by
  unfold InferCompoundClosure4Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post23 W _ _ := h _ _ _ hF
  unfold Post23 InferCompoundClosure4Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 24 (`source_sort_level`): `SourceSortLevelSpec` at one call. -/
def Post24 (W : World) (x : In (24 : Fin 147)) (w : Out (24 : Fin 147)) : Prop :=
  SourceSortLevelSpec W (fun a1 a2 a3 a4 => point x w (show In (24 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of24 {W : World} {F : In (24 : Fin 147) → Core pureSignature (Out (24 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (24 : Fin 147)} {w : Out (24 : Fin 147)}
    (hS : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (24 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post24 W x w := by
  unfold Post24 SourceSortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post24 {W : World} {F : In (24 : Fin 147) → Core pureSignature (Out (24 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post24 W x w) : SourceSortLevelSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (24 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold SourceSortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post24 W _ _ := h _ _ _ hF
  unfold Post24 SourceSortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 25 (`sort_level`): `SortLevelSpec` at one call. -/
def Post25 (W : World) (x : In (25 : Fin 147)) (w : Out (25 : Fin 147)) : Prop :=
  SortLevelSpec W (fun a1 a2 => point x w (show In (25 : Fin 147) from (a1, a2)))

theorem post_of25 {W : World} {F : In (25 : Fin 147) → Core pureSignature (Out (25 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (25 : Fin 147)} {w : Out (25 : Fin 147)}
    (hS : SortLevelSpec W (fun a1 a2 => atCursor F q (show In (25 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post25 W x w := by
  unfold Post25 SortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post25 {W : World} {F : In (25 : Fin 147) → Core pureSignature (Out (25 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post25 W x w) : SortLevelSpec W (fun a1 a2 => atCursor F q (show In (25 : Fin 147) from (a1, a2))) := by
  unfold SortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post25 W _ _ := h _ _ _ hF
  unfold Post25 SortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 26 (`whnf`): `WhnfSpec` at one call. -/
def Post26 (W : World) (x : In (26 : Fin 147)) (w : Out (26 : Fin 147)) : Prop :=
  WhnfSpec W (fun a1 a2 => point x w (show In (26 : Fin 147) from (a1, a2)))

theorem post_of26 {W : World} {F : In (26 : Fin 147) → Core pureSignature (Out (26 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (26 : Fin 147)} {w : Out (26 : Fin 147)}
    (hS : WhnfSpec W (fun a1 a2 => atCursor F q (show In (26 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post26 W x w := by
  unfold Post26 WhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post26 {W : World} {F : In (26 : Fin 147) → Core pureSignature (Out (26 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post26 W x w) : WhnfSpec W (fun a1 a2 => atCursor F q (show In (26 : Fin 147) from (a1, a2))) := by
  unfold WhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post26 W _ _ := h _ _ _ hF
  unfold Post26 WhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 27 (`observe_whnf`): `ObserveWhnfSpec` at one call. -/
def Post27 (W : World) (x : In (27 : Fin 147)) (w : Out (27 : Fin 147)) : Prop :=
  ObserveWhnfSpec W (fun a1 a2 a3 a4 => point x w (show In (27 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of27 {W : World} {F : In (27 : Fin 147) → Core pureSignature (Out (27 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (27 : Fin 147)} {w : Out (27 : Fin 147)}
    (hS : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (27 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post27 W x w := by
  unfold Post27 ObserveWhnfSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post27 {W : World} {F : In (27 : Fin 147) → Core pureSignature (Out (27 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post27 W x w) : ObserveWhnfSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (27 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ObserveWhnfSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post27 W _ _ := h _ _ _ hF
  unfold Post27 ObserveWhnfSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 28 (`infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once`): `UnderInferFullClosureSpec` at one call. -/
def Post28 (W : World) (x : In (28 : Fin 147)) (w : Out (28 : Fin 147)) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In (28 : Fin 147) from (a1, a2)))

theorem post_of28 {W : World} {F : In (28 : Fin 147) → Core pureSignature (Out (28 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (28 : Fin 147)} {w : Out (28 : Fin 147)}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (28 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post28 W x w := by
  unfold Post28 UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post28 {W : World} {F : In (28 : Fin 147) → Core pureSignature (Out (28 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post28 W x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (28 : Fin 147) from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post28 W _ _ := h _ _ _ hF
  unfold Post28 UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 29 (`infer_compound_loop1`): `InferCompoundLoop1Spec` at one call. -/
def Post29 (W : World) (x : In (29 : Fin 147)) (w : Out (29 : Fin 147)) : Prop :=
  InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => point x w (show In (29 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))

theorem post_of29 {W : World} {F : In (29 : Fin 147) → Core pureSignature (Out (29 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (29 : Fin 147)} {w : Out (29 : Fin 147)}
    (hS : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In (29 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))) (hF : F x q = ok (w, mid)) : Post29 W x w := by
  unfold Post29 InferCompoundLoop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post29 {W : World} {F : In (29 : Fin 147) → Core pureSignature (Out (29 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post29 W x w) : InferCompoundLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In (29 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) := by
  unfold InferCompoundLoop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post29 W _ _ := h _ _ _ hF
  unfold Post29 InferCompoundLoop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 30 (`ty_value`): `TyValueSpec` at one call. -/
def Post30 (W : World) (x : In (30 : Fin 147)) (w : Out (30 : Fin 147)) : Prop :=
  TyValueSpec W (fun a1 a2 => point x w (show In (30 : Fin 147) from (a1, a2)))

theorem post_of30 {W : World} {F : In (30 : Fin 147) → Core pureSignature (Out (30 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (30 : Fin 147)} {w : Out (30 : Fin 147)}
    (hS : TyValueSpec W (fun a1 a2 => atCursor F q (show In (30 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post30 W x w := by
  unfold Post30 TyValueSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post30 {W : World} {F : In (30 : Fin 147) → Core pureSignature (Out (30 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post30 W x w) : TyValueSpec W (fun a1 a2 => atCursor F q (show In (30 : Fin 147) from (a1, a2))) := by
  unfold TyValueSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post30 W _ _ := h _ _ _ hF
  unfold Post30 TyValueSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 31 (`eval`): `EvalFnSpec` at one call. -/
def Post31 (W : World) (x : In (31 : Fin 147)) (w : Out (31 : Fin 147)) : Prop :=
  EvalFnSpec W (fun a1 a2 a3 => point x w (show In (31 : Fin 147) from (a1, a2, a3)))

theorem post_of31 {W : World} {F : In (31 : Fin 147) → Core pureSignature (Out (31 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (31 : Fin 147)} {w : Out (31 : Fin 147)}
    (hS : EvalFnSpec W (fun a1 a2 a3 => atCursor F q (show In (31 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post31 W x w := by
  unfold Post31 EvalFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post31 {W : World} {F : In (31 : Fin 147) → Core pureSignature (Out (31 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post31 W x w) : EvalFnSpec W (fun a1 a2 a3 => atCursor F q (show In (31 : Fin 147) from (a1, a2, a3))) := by
  unfold EvalFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post31 W _ _ := h _ _ _ hF
  unfold Post31 EvalFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 32 (`eval_leaf`): `EvalPackedSpec` at one call. -/
def Post32 (W : World) (x : In (32 : Fin 147)) (w : Out (32 : Fin 147)) : Prop :=
  EvalPackedSpec W (fun a1 a2 a3 a4 => point x w (show In (32 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of32 {W : World} {F : In (32 : Fin 147) → Core pureSignature (Out (32 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (32 : Fin 147)} {w : Out (32 : Fin 147)}
    (hS : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (32 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post32 W x w := by
  unfold Post32 EvalPackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post32 {W : World} {F : In (32 : Fin 147) → Core pureSignature (Out (32 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post32 W x w) : EvalPackedSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (32 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalPackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post32 W _ _ := h _ _ _ hF
  unfold Post32 EvalPackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 33 (`local`): `LocalSpec` at one call. -/
def Post33 (W : World) (x : In (33 : Fin 147)) (w : Out (33 : Fin 147)) : Prop :=
  LocalSpec W (fun a1 a2 => point x w (show In (33 : Fin 147) from (a1, a2)))

theorem post_of33 {W : World} {F : In (33 : Fin 147) → Core pureSignature (Out (33 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (33 : Fin 147)} {w : Out (33 : Fin 147)}
    (hS : LocalSpec W (fun a1 a2 => atCursor F q (show In (33 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post33 W x w := by
  unfold Post33 LocalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post33 {W : World} {F : In (33 : Fin 147) → Core pureSignature (Out (33 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post33 W x w) : LocalSpec W (fun a1 a2 => atCursor F q (show In (33 : Fin 147) from (a1, a2))) := by
  unfold LocalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post33 W _ _ := h _ _ _ hF
  unfold Post33 LocalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 34 (`make_local`): `LocalSpec` at one call. -/
def Post34 (W : World) (x : In (34 : Fin 147)) (w : Out (34 : Fin 147)) : Prop :=
  LocalSpec W (fun a1 a2 => point x w (show In (34 : Fin 147) from (a1, a2)))

theorem post_of34 {W : World} {F : In (34 : Fin 147) → Core pureSignature (Out (34 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (34 : Fin 147)} {w : Out (34 : Fin 147)}
    (hS : LocalSpec W (fun a1 a2 => atCursor F q (show In (34 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post34 W x w := by
  unfold Post34 LocalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post34 {W : World} {F : In (34 : Fin 147) → Core pureSignature (Out (34 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post34 W x w) : LocalSpec W (fun a1 a2 => atCursor F q (show In (34 : Fin 147) from (a1, a2))) := by
  unfold LocalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post34 W _ _ := h _ _ _ hF
  unfold Post34 LocalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 35 (`lam_domain`): `LamDomainSpec` at one call. -/
def Post35 (W : World) (x : In (35 : Fin 147)) (w : Out (35 : Fin 147)) : Prop :=
  LamDomainSpec W (fun a1 a2 => point x w (show In (35 : Fin 147) from (a1, a2)))

theorem post_of35 {W : World} {F : In (35 : Fin 147) → Core pureSignature (Out (35 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (35 : Fin 147)} {w : Out (35 : Fin 147)}
    (hS : LamDomainSpec W (fun a1 a2 => atCursor F q (show In (35 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post35 W x w := by
  unfold Post35 LamDomainSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post35 {W : World} {F : In (35 : Fin 147) → Core pureSignature (Out (35 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post35 W x w) : LamDomainSpec W (fun a1 a2 => atCursor F q (show In (35 : Fin 147) from (a1, a2))) := by
  unfold LamDomainSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post35 W _ _ := h _ _ _ hF
  unfold Post35 LamDomainSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 36 (`infer_compound_loop1_loop2`): `InferCompoundLoop1Loop2Spec` at one call. -/
def Post36 (W : World) (x : In (36 : Fin 147)) (w : Out (36 : Fin 147)) : Prop :=
  InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => point x w (show In (36 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))

theorem post_of36 {W : World} {F : In (36 : Fin 147) → Core pureSignature (Out (36 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (36 : Fin 147)} {w : Out (36 : Fin 147)}
    (hS : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor F q (show In (36 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38)))) (hF : F x q = ok (w, mid)) : Post36 W x w := by
  unfold Post36 InferCompoundLoop1Loop2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post36 {W : World} {F : In (36 : Fin 147) → Core pureSignature (Out (36 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post36 W x w) : InferCompoundLoop1Loop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => atCursor F q (show In (36 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38))) := by
  unfold InferCompoundLoop1Loop2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post36 W _ _ := h _ _ _ hF
  unfold Post36 InferCompoundLoop1Loop2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 37 (`conv_types`): `ConvTypesSpec` at one call. -/
def Post37 (W : World) (x : In (37 : Fin 147)) (w : Out (37 : Fin 147)) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In (37 : Fin 147) from (a1, a2, a3)))

theorem post_of37 {W : World} {F : In (37 : Fin 147) → Core pureSignature (Out (37 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (37 : Fin 147)} {w : Out (37 : Fin 147)}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (37 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post37 W x w := by
  unfold Post37 ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post37 {W : World} {F : In (37 : Fin 147) → Core pureSignature (Out (37 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post37 W x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (37 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post37 W _ _ := h _ _ _ hF
  unfold Post37 ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 38 (`conv`): `ConvTypesSpec` at one call. -/
def Post38 (W : World) (x : In (38 : Fin 147)) (w : Out (38 : Fin 147)) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In (38 : Fin 147) from (a1, a2, a3)))

theorem post_of38 {W : World} {F : In (38 : Fin 147) → Core pureSignature (Out (38 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (38 : Fin 147)} {w : Out (38 : Fin 147)}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (38 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post38 W x w := by
  unfold Post38 ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post38 {W : World} {F : In (38 : Fin 147) → Core pureSignature (Out (38 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post38 W x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (38 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post38 W _ _ := h _ _ _ hF
  unfold Post38 ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 39 (`conv_loop0`): `ConvLoop0Spec` at one call. -/
def Post39 (W : World) (x : In (39 : Fin 147)) (w : Out (39 : Fin 147)) : Prop :=
  ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In (39 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

theorem post_of39 {W : World} {F : In (39 : Fin 147) → Core pureSignature (Out (39 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (39 : Fin 147)} {w : Out (39 : Fin 147)}
    (hS : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (39 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post39 W x w := by
  unfold Post39 ConvLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post39 {W : World} {F : In (39 : Fin 147) → Core pureSignature (Out (39 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post39 W x w) : ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (39 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold ConvLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post39 W _ _ := h _ _ _ hF
  unfold Post39 ConvLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 40 (`conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFail.call_once`): `ConvClosureSpec` at one call. -/
def Post40 (W : World) (x : In (40 : Fin 147)) (w : Out (40 : Fin 147)) : Prop :=
  ConvClosureSpec W (fun a1 a2 => point x w (show In (40 : Fin 147) from (a1, a2)))

theorem post_of40 {W : World} {F : In (40 : Fin 147) → Core pureSignature (Out (40 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (40 : Fin 147)} {w : Out (40 : Fin 147)}
    (hS : ConvClosureSpec W (fun a1 a2 => atCursor F q (show In (40 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post40 W x w := by
  unfold Post40 ConvClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post40 {W : World} {F : In (40 : Fin 147) → Core pureSignature (Out (40 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post40 W x w) : ConvClosureSpec W (fun a1 a2 => atCursor F q (show In (40 : Fin 147) from (a1, a2))) := by
  unfold ConvClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post40 W _ _ := h _ _ _ hF
  unfold Post40 ConvClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 41 (`conv_step`): `ConvStepSpec` at one call. -/
def Post41 (W : World) (x : In (41 : Fin 147)) (w : Out (41 : Fin 147)) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In (41 : Fin 147) from (a1, a2, a3)))

theorem post_of41 {W : World} {F : In (41 : Fin 147) → Core pureSignature (Out (41 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (41 : Fin 147)} {w : Out (41 : Fin 147)}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (41 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post41 W x w := by
  unfold Post41 ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post41 {W : World} {F : In (41 : Fin 147) → Core pureSignature (Out (41 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post41 W x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (41 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post41 W _ _ := h _ _ _ hF
  unfold Post41 ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 42 (`conv_cold`): `ConvStepSpec` at one call. -/
def Post42 (W : World) (x : In (42 : Fin 147)) (w : Out (42 : Fin 147)) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In (42 : Fin 147) from (a1, a2, a3)))

theorem post_of42 {W : World} {F : In (42 : Fin 147) → Core pureSignature (Out (42 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (42 : Fin 147)} {w : Out (42 : Fin 147)}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (42 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post42 W x w := by
  unfold Post42 ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post42 {W : World} {F : In (42 : Fin 147) → Core pureSignature (Out (42 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post42 W x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (42 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post42 W _ _ := h _ _ _ hF
  unfold Post42 ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 43 (`conv_unit`): `ConvTypesSpec` at one call. -/
def Post43 (W : World) (x : In (43 : Fin 147)) (w : Out (43 : Fin 147)) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In (43 : Fin 147) from (a1, a2, a3)))

theorem post_of43 {W : World} {F : In (43 : Fin 147) → Core pureSignature (Out (43 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (43 : Fin 147)} {w : Out (43 : Fin 147)}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (43 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post43 W x w := by
  unfold Post43 ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post43 {W : World} {F : In (43 : Fin 147) → Core pureSignature (Out (43 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post43 W x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (43 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post43 W _ _ := h _ _ _ hF
  unfold Post43 ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 44 (`value_type`): `ValueTypeSpec` at one call. -/
def Post44 (W : World) (x : In (44 : Fin 147)) (w : Out (44 : Fin 147)) : Prop :=
  ValueTypeSpec W (fun a1 a2 => point x w (show In (44 : Fin 147) from (a1, a2)))

theorem post_of44 {W : World} {F : In (44 : Fin 147) → Core pureSignature (Out (44 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (44 : Fin 147)} {w : Out (44 : Fin 147)}
    (hS : ValueTypeSpec W (fun a1 a2 => atCursor F q (show In (44 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post44 W x w := by
  unfold Post44 ValueTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post44 {W : World} {F : In (44 : Fin 147) → Core pureSignature (Out (44 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post44 W x w) : ValueTypeSpec W (fun a1 a2 => atCursor F q (show In (44 : Fin 147) from (a1, a2))) := by
  unfold ValueTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post44 W _ _ := h _ _ _ hF
  unfold Post44 ValueTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 45 (`type_level`): `TypeLevelSpec` at one call. -/
def Post45 (W : World) (x : In (45 : Fin 147)) (w : Out (45 : Fin 147)) : Prop :=
  TypeLevelSpec W (fun a1 a2 => point x w (show In (45 : Fin 147) from (a1, a2)))

theorem post_of45 {W : World} {F : In (45 : Fin 147) → Core pureSignature (Out (45 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (45 : Fin 147)} {w : Out (45 : Fin 147)}
    (hS : TypeLevelSpec W (fun a1 a2 => atCursor F q (show In (45 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post45 W x w := by
  unfold Post45 TypeLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post45 {W : World} {F : In (45 : Fin 147) → Core pureSignature (Out (45 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post45 W x w) : TypeLevelSpec W (fun a1 a2 => atCursor F q (show In (45 : Fin 147) from (a1, a2))) := by
  unfold TypeLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post45 W _ _ := h _ _ _ hF
  unfold Post45 TypeLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 46 (`type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once`): `TypeLevelClosureSpec` at one call. -/
def Post46 (W : World) (x : In (46 : Fin 147)) (w : Out (46 : Fin 147)) : Prop :=
  TypeLevelClosureSpec W (fun a1 a2 => point x w (show In (46 : Fin 147) from (a1, a2)))

theorem post_of46 {W : World} {F : In (46 : Fin 147) → Core pureSignature (Out (46 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (46 : Fin 147)} {w : Out (46 : Fin 147)}
    (hS : TypeLevelClosureSpec W (fun a1 a2 => atCursor F q (show In (46 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post46 W x w := by
  unfold Post46 TypeLevelClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post46 {W : World} {F : In (46 : Fin 147) → Core pureSignature (Out (46 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post46 W x w) : TypeLevelClosureSpec W (fun a1 a2 => atCursor F q (show In (46 : Fin 147) from (a1, a2))) := by
  unfold TypeLevelClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post46 W _ _ := h _ _ _ hF
  unfold Post46 TypeLevelClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 47 (`type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once`): `TypeLevelInnerClosureSpec` at one call. -/
def Post47 (W : World) (x : In (47 : Fin 147)) (w : Out (47 : Fin 147)) : Prop :=
  TypeLevelInnerClosureSpec W (fun a1 a2 => point x w (show In (47 : Fin 147) from (a1, a2)))

theorem post_of47 {W : World} {F : In (47 : Fin 147) → Core pureSignature (Out (47 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (47 : Fin 147)} {w : Out (47 : Fin 147)}
    (hS : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor F q (show In (47 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post47 W x w := by
  unfold Post47 TypeLevelInnerClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post47 {W : World} {F : In (47 : Fin 147) → Core pureSignature (Out (47 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post47 W x w) : TypeLevelInnerClosureSpec W (fun a1 a2 => atCursor F q (show In (47 : Fin 147) from (a1, a2))) := by
  unfold TypeLevelInnerClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post47 W _ _ := h _ _ _ hF
  unfold Post47 TypeLevelInnerClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 48 (`value_sort_level`): `ValueSortLevelSpec` at one call. -/
def Post48 (W : World) (x : In (48 : Fin 147)) (w : Out (48 : Fin 147)) : Prop :=
  ValueSortLevelSpec W (fun a1 a2 a3 => point x w (show In (48 : Fin 147) from (a1, a2, a3)))

theorem post_of48 {W : World} {F : In (48 : Fin 147) → Core pureSignature (Out (48 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (48 : Fin 147)} {w : Out (48 : Fin 147)}
    (hS : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor F q (show In (48 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post48 W x w := by
  unfold Post48 ValueSortLevelSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post48 {W : World} {F : In (48 : Fin 147) → Core pureSignature (Out (48 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post48 W x w) : ValueSortLevelSpec W (fun a1 a2 a3 => atCursor F q (show In (48 : Fin 147) from (a1, a2, a3))) := by
  unfold ValueSortLevelSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post48 W _ _ := h _ _ _ hF
  unfold Post48 ValueSortLevelSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 49 (`value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once`): `ValueTypeClosureSpec` at one call. -/
def Post49 (W : World) (x : In (49 : Fin 147)) (w : Out (49 : Fin 147)) : Prop :=
  ValueTypeClosureSpec W (fun a1 a2 => point x w (show In (49 : Fin 147) from (a1, a2)))

theorem post_of49 {W : World} {F : In (49 : Fin 147) → Core pureSignature (Out (49 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (49 : Fin 147)} {w : Out (49 : Fin 147)}
    (hS : ValueTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (49 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post49 W x w := by
  unfold Post49 ValueTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post49 {W : World} {F : In (49 : Fin 147) → Core pureSignature (Out (49 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post49 W x w) : ValueTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (49 : Fin 147) from (a1, a2))) := by
  unfold ValueTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post49 W _ _ := h _ _ _ hF
  unfold Post49 ValueTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 50 (`spine_type`): `SpineTypeSpec` at one call. -/
def Post50 (W : World) (x : In (50 : Fin 147)) (w : Out (50 : Fin 147)) : Prop :=
  SpineTypeSpec W (fun a1 a2 a3 a4 => point x w (show In (50 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of50 {W : World} {F : In (50 : Fin 147) → Core pureSignature (Out (50 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (50 : Fin 147)} {w : Out (50 : Fin 147)}
    (hS : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (50 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post50 W x w := by
  unfold Post50 SpineTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post50 {W : World} {F : In (50 : Fin 147) → Core pureSignature (Out (50 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post50 W x w) : SpineTypeSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (50 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold SpineTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post50 W _ _ := h _ _ _ hF
  unfold Post50 SpineTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 51 (`spine_type_loop`): `SpineTypeLoopSpec` at one call. -/
def Post51 (W : World) (x : In (51 : Fin 147)) (w : Out (51 : Fin 147)) : Prop :=
  SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => point x w (show In (51 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))

theorem post_of51 {W : World} {F : In (51 : Fin 147) → Core pureSignature (Out (51 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (51 : Fin 147)} {w : Out (51 : Fin 147)}
    (hS : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In (51 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))) (hF : F x q = ok (w, mid)) : Post51 W x w := by
  unfold Post51 SpineTypeLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post51 {W : World} {F : In (51 : Fin 147) → Core pureSignature (Out (51 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post51 W x w) : SpineTypeLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In (51 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) := by
  unfold SpineTypeLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post51 W _ _ := h _ _ _ hF
  unfold Post51 SpineTypeLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 52 (`checked_type`): `CheckedTypeSpec` at one call. -/
def Post52 (W : World) (x : In (52 : Fin 147)) (w : Out (52 : Fin 147)) : Prop :=
  CheckedTypeSpec W (fun a1 a2 => point x w (show In (52 : Fin 147) from (a1, a2)))

theorem post_of52 {W : World} {F : In (52 : Fin 147) → Core pureSignature (Out (52 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (52 : Fin 147)} {w : Out (52 : Fin 147)}
    (hS : CheckedTypeSpec W (fun a1 a2 => atCursor F q (show In (52 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post52 W x w := by
  unfold Post52 CheckedTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post52 {W : World} {F : In (52 : Fin 147) → Core pureSignature (Out (52 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post52 W x w) : CheckedTypeSpec W (fun a1 a2 => atCursor F q (show In (52 : Fin 147) from (a1, a2))) := by
  unfold CheckedTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post52 W _ _ := h _ _ _ hF
  unfold Post52 CheckedTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 53 (`checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once`): `CheckedTypeClosureSpec` at one call. -/
def Post53 (W : World) (x : In (53 : Fin 147)) (w : Out (53 : Fin 147)) : Prop :=
  CheckedTypeClosureSpec W (fun a1 a2 => point x w (show In (53 : Fin 147) from (a1, a2)))

theorem post_of53 {W : World} {F : In (53 : Fin 147) → Core pureSignature (Out (53 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (53 : Fin 147)} {w : Out (53 : Fin 147)}
    (hS : CheckedTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (53 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post53 W x w := by
  unfold Post53 CheckedTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post53 {W : World} {F : In (53 : Fin 147) → Core pureSignature (Out (53 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post53 W x w) : CheckedTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (53 : Fin 147) from (a1, a2))) := by
  unfold CheckedTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post53 W _ _ := h _ _ _ hF
  unfold Post53 CheckedTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 54 (`checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once`): `CheckedTypeClosure2Spec` at one call. -/
def Post54 (W : World) (x : In (54 : Fin 147)) (w : Out (54 : Fin 147)) : Prop :=
  CheckedTypeClosure2Spec W (fun a1 a2 => point x w (show In (54 : Fin 147) from (a1, a2)))

theorem post_of54 {W : World} {F : In (54 : Fin 147) → Core pureSignature (Out (54 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (54 : Fin 147)} {w : Out (54 : Fin 147)}
    (hS : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor F q (show In (54 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post54 W x w := by
  unfold Post54 CheckedTypeClosure2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post54 {W : World} {F : In (54 : Fin 147) → Core pureSignature (Out (54 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post54 W x w) : CheckedTypeClosure2Spec W (fun a1 a2 => atCursor F q (show In (54 : Fin 147) from (a1, a2))) := by
  unfold CheckedTypeClosure2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post54 W _ _ := h _ _ _ hF
  unfold Post54 CheckedTypeClosure2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 55 (`checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once`): `CheckedTypeClosure1Spec` at one call. -/
def Post55 (W : World) (x : In (55 : Fin 147)) (w : Out (55 : Fin 147)) : Prop :=
  CheckedTypeClosure1Spec W (fun a1 a2 => point x w (show In (55 : Fin 147) from (a1, a2)))

theorem post_of55 {W : World} {F : In (55 : Fin 147) → Core pureSignature (Out (55 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (55 : Fin 147)} {w : Out (55 : Fin 147)}
    (hS : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor F q (show In (55 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post55 W x w := by
  unfold Post55 CheckedTypeClosure1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post55 {W : World} {F : In (55 : Fin 147) → Core pureSignature (Out (55 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post55 W x w) : CheckedTypeClosure1Spec W (fun a1 a2 => atCursor F q (show In (55 : Fin 147) from (a1, a2))) := by
  unfold CheckedTypeClosure1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post55 W _ _ := h _ _ _ hF
  unfold Post55 CheckedTypeClosure1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 56 (`checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once`): `UnderInferFullClosureSpec` at one call. -/
def Post56 (W : World) (x : In (56 : Fin 147)) (w : Out (56 : Fin 147)) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In (56 : Fin 147) from (a1, a2)))

theorem post_of56 {W : World} {F : In (56 : Fin 147) → Core pureSignature (Out (56 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (56 : Fin 147)} {w : Out (56 : Fin 147)}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (56 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post56 W x w := by
  unfold Post56 UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post56 {W : World} {F : In (56 : Fin 147) → Core pureSignature (Out (56 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post56 W x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (56 : Fin 147) from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post56 W _ _ := h _ _ _ hF
  unfold Post56 UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 57 (`pi_domain`): `PiDomainSpec` at one call. -/
def Post57 (W : World) (x : In (57 : Fin 147)) (w : Out (57 : Fin 147)) : Prop :=
  PiDomainSpec W (fun a1 a2 => point x w (show In (57 : Fin 147) from (a1, a2)))

theorem post_of57 {W : World} {F : In (57 : Fin 147) → Core pureSignature (Out (57 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (57 : Fin 147)} {w : Out (57 : Fin 147)}
    (hS : PiDomainSpec W (fun a1 a2 => atCursor F q (show In (57 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post57 W x w := by
  unfold Post57 PiDomainSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post57 {W : World} {F : In (57 : Fin 147) → Core pureSignature (Out (57 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post57 W x w) : PiDomainSpec W (fun a1 a2 => atCursor F q (show In (57 : Fin 147) from (a1, a2))) := by
  unfold PiDomainSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post57 W _ _ := h _ _ _ hF
  unfold Post57 PiDomainSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 58 (`ty_pi`): `TyPiSpec` at one call. -/
def Post58 (W : World) (x : In (58 : Fin 147)) (w : Out (58 : Fin 147)) : Prop :=
  TyPiSpec W (fun a1 a2 => point x w (show In (58 : Fin 147) from (a1, a2)))

theorem post_of58 {W : World} {F : In (58 : Fin 147) → Core pureSignature (Out (58 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (58 : Fin 147)} {w : Out (58 : Fin 147)}
    (hS : TyPiSpec W (fun a1 a2 => atCursor F q (show In (58 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post58 W x w := by
  unfold Post58 TyPiSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post58 {W : World} {F : In (58 : Fin 147) → Core pureSignature (Out (58 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post58 W x w) : TyPiSpec W (fun a1 a2 => atCursor F q (show In (58 : Fin 147) from (a1, a2))) := by
  unfold TyPiSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post58 W _ _ := h _ _ _ hF
  unfold Post58 TyPiSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 59 (`head_type`): `HeadTypeSpec` at one call. -/
def Post59 (W : World) (x : In (59 : Fin 147)) (w : Out (59 : Fin 147)) : Prop :=
  HeadTypeSpec W (fun a1 a2 => point x w (show In (59 : Fin 147) from (a1, a2)))

theorem post_of59 {W : World} {F : In (59 : Fin 147) → Core pureSignature (Out (59 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (59 : Fin 147)} {w : Out (59 : Fin 147)}
    (hS : HeadTypeSpec W (fun a1 a2 => atCursor F q (show In (59 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post59 W x w := by
  unfold Post59 HeadTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post59 {W : World} {F : In (59 : Fin 147) → Core pureSignature (Out (59 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post59 W x w) : HeadTypeSpec W (fun a1 a2 => atCursor F q (show In (59 : Fin 147) from (a1, a2))) := by
  unfold HeadTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post59 W _ _ := h _ _ _ hF
  unfold Post59 HeadTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 60 (`const_type`): `ConstTypeSpec` at one call. -/
def Post60 (W : World) (x : In (60 : Fin 147)) (w : Out (60 : Fin 147)) : Prop :=
  ConstTypeSpec W (fun a1 a2 a3 => point x w (show In (60 : Fin 147) from (a1, a2, a3)))

theorem post_of60 {W : World} {F : In (60 : Fin 147) → Core pureSignature (Out (60 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (60 : Fin 147)} {w : Out (60 : Fin 147)}
    (hS : ConstTypeSpec W (fun a1 a2 a3 => atCursor F q (show In (60 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post60 W x w := by
  unfold Post60 ConstTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post60 {W : World} {F : In (60 : Fin 147) → Core pureSignature (Out (60 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post60 W x w) : ConstTypeSpec W (fun a1 a2 a3 => atCursor F q (show In (60 : Fin 147) from (a1, a2, a3))) := by
  unfold ConstTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post60 W _ _ := h _ _ _ hF
  unfold Post60 ConstTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 61 (`checked_head_type`): `CheckedHeadTypeSpec` at one call. -/
def Post61 (W : World) (x : In (61 : Fin 147)) (w : Out (61 : Fin 147)) : Prop :=
  CheckedHeadTypeSpec W (fun a1 a2 => point x w (show In (61 : Fin 147) from (a1, a2)))

theorem post_of61 {W : World} {F : In (61 : Fin 147) → Core pureSignature (Out (61 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (61 : Fin 147)} {w : Out (61 : Fin 147)}
    (hS : CheckedHeadTypeSpec W (fun a1 a2 => atCursor F q (show In (61 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post61 W x w := by
  unfold Post61 CheckedHeadTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post61 {W : World} {F : In (61 : Fin 147) → Core pureSignature (Out (61 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post61 W x w) : CheckedHeadTypeSpec W (fun a1 a2 => atCursor F q (show In (61 : Fin 147) from (a1, a2))) := by
  unfold CheckedHeadTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post61 W _ _ := h _ _ _ hF
  unfold Post61 CheckedHeadTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 62 (`conv_structure_eta`): `ConvTypesSpec` at one call. -/
def Post62 (W : World) (x : In (62 : Fin 147)) (w : Out (62 : Fin 147)) : Prop :=
  ConvTypesSpec W (fun a1 a2 a3 => point x w (show In (62 : Fin 147) from (a1, a2, a3)))

theorem post_of62 {W : World} {F : In (62 : Fin 147) → Core pureSignature (Out (62 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (62 : Fin 147)} {w : Out (62 : Fin 147)}
    (hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (62 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post62 W x w := by
  unfold Post62 ConvTypesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post62 {W : World} {F : In (62 : Fin 147) → Core pureSignature (Out (62 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post62 W x w) : ConvTypesSpec W (fun a1 a2 a3 => atCursor F q (show In (62 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvTypesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post62 W _ _ := h _ _ _ hF
  unfold Post62 ConvTypesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 63 (`conv_structure_eta_loop`): `ConvStructureEtaLoopSpec` at one call. -/
def Post63 (W : World) (x : In (63 : Fin 147)) (w : Out (63 : Fin 147)) : Prop :=
  ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (63 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of63 {W : World} {F : In (63 : Fin 147) → Core pureSignature (Out (63 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (63 : Fin 147)} {w : Out (63 : Fin 147)}
    (hS : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (63 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post63 W x w := by
  unfold Post63 ConvStructureEtaLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post63 {W : World} {F : In (63 : Fin 147) → Core pureSignature (Out (63 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post63 W x w) : ConvStructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (63 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConvStructureEtaLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post63 W _ _ := h _ _ _ hF
  unfold Post63 ConvStructureEtaLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 64 (`conv_lambdas`): `ConvLambdasSpec` at one call. -/
def Post64 (W : World) (x : In (64 : Fin 147)) (w : Out (64 : Fin 147)) : Prop :=
  ConvLambdasSpec W (fun a1 a2 a3 => point x w (show In (64 : Fin 147) from (a1, a2, a3)))

theorem post_of64 {W : World} {F : In (64 : Fin 147) → Core pureSignature (Out (64 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (64 : Fin 147)} {w : Out (64 : Fin 147)}
    (hS : ConvLambdasSpec W (fun a1 a2 a3 => atCursor F q (show In (64 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post64 W x w := by
  unfold Post64 ConvLambdasSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post64 {W : World} {F : In (64 : Fin 147) → Core pureSignature (Out (64 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post64 W x w) : ConvLambdasSpec W (fun a1 a2 a3 => atCursor F q (show In (64 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvLambdasSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post64 W _ _ := h _ _ _ hF
  unfold Post64 ConvLambdasSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 65 (`conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut`): `ConvLambdasClosureSpec` at one call. -/
def Post65 (W : World) (x : In (65 : Fin 147)) (w : Out (65 : Fin 147)) : Prop :=
  ConvLambdasClosureSpec W (fun a1 a2 => point x w (show In (65 : Fin 147) from (a1, a2)))

theorem post_of65 {W : World} {F : In (65 : Fin 147) → Core pureSignature (Out (65 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (65 : Fin 147)} {w : Out (65 : Fin 147)}
    (hS : ConvLambdasClosureSpec W (fun a1 a2 => atCursor F q (show In (65 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post65 W x w := by
  unfold Post65 ConvLambdasClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post65 {W : World} {F : In (65 : Fin 147) → Core pureSignature (Out (65 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post65 W x w) : ConvLambdasClosureSpec W (fun a1 a2 => atCursor F q (show In (65 : Fin 147) from (a1, a2))) := by
  unfold ConvLambdasClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post65 W _ _ := h _ _ _ hF
  unfold Post65 ConvLambdasClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 66 (`conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop`): `ConvLambdasLoopSpec` at one call. -/
def Post66 (W : World) (x : In (66 : Fin 147)) (w : Out (66 : Fin 147)) : Prop :=
  ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (66 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of66 {W : World} {F : In (66 : Fin 147) → Core pureSignature (Out (66 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (66 : Fin 147)} {w : Out (66 : Fin 147)}
    (hS : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (66 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post66 W x w := by
  unfold Post66 ConvLambdasLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post66 {W : World} {F : In (66 : Fin 147) → Core pureSignature (Out (66 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post66 W x w) : ConvLambdasLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (66 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ConvLambdasLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post66 W _ _ := h _ _ _ hF
  unfold Post66 ConvLambdasLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 67 (`body_type`): `BodyTypeSpec` at one call. -/
def Post67 (W : World) (x : In (67 : Fin 147)) (w : Out (67 : Fin 147)) : Prop :=
  BodyTypeSpec W (fun a1 a2 a3 => point x w (show In (67 : Fin 147) from (a1, a2, a3)))

theorem post_of67 {W : World} {F : In (67 : Fin 147) → Core pureSignature (Out (67 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (67 : Fin 147)} {w : Out (67 : Fin 147)}
    (hS : BodyTypeSpec W (fun a1 a2 a3 => atCursor F q (show In (67 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post67 W x w := by
  unfold Post67 BodyTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post67 {W : World} {F : In (67 : Fin 147) → Core pureSignature (Out (67 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post67 W x w) : BodyTypeSpec W (fun a1 a2 a3 => atCursor F q (show In (67 : Fin 147) from (a1, a2, a3))) := by
  unfold BodyTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post67 W _ _ := h _ _ _ hF
  unfold Post67 BodyTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 68 (`string_constructor`): `StringCtorSpec` at one call. -/
def Post68 (W : World) (x : In (68 : Fin 147)) (w : Out (68 : Fin 147)) : Prop :=
  StringCtorSpec W (fun a1 a2 => point x w (show In (68 : Fin 147) from (a1, a2)))

theorem post_of68 {W : World} {F : In (68 : Fin 147) → Core pureSignature (Out (68 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (68 : Fin 147)} {w : Out (68 : Fin 147)}
    (hS : StringCtorSpec W (fun a1 a2 => atCursor F q (show In (68 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post68 W x w := by
  unfold Post68 StringCtorSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post68 {W : World} {F : In (68 : Fin 147) → Core pureSignature (Out (68 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post68 W x w) : StringCtorSpec W (fun a1 a2 => atCursor F q (show In (68 : Fin 147) from (a1, a2))) := by
  unfold StringCtorSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post68 W _ _ := h _ _ _ hF
  unfold Post68 StringCtorSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 69 (`string_list`): `StringListSpec` at one call. -/
def Post69 (W : World) (x : In (69 : Fin 147)) (w : Out (69 : Fin 147)) : Prop :=
  StringListSpec W (fun a1 a2 => point x w (show In (69 : Fin 147) from (a1, a2)))

theorem post_of69 {W : World} {F : In (69 : Fin 147) → Core pureSignature (Out (69 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (69 : Fin 147)} {w : Out (69 : Fin 147)}
    (hS : StringListSpec W (fun a1 a2 => atCursor F q (show In (69 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post69 W x w := by
  unfold Post69 StringListSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post69 {W : World} {F : In (69 : Fin 147) → Core pureSignature (Out (69 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post69 W x w) : StringListSpec W (fun a1 a2 => atCursor F q (show In (69 : Fin 147) from (a1, a2))) := by
  unfold StringListSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post69 W _ _ := h _ _ _ hF
  unfold Post69 StringListSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 71 (`conv_eta`): `ConvEtaSpec` at one call. -/
def Post71 (W : World) (x : In (71 : Fin 147)) (w : Out (71 : Fin 147)) : Prop :=
  ConvEtaSpec W (fun a1 a2 a3 => point x w (show In (71 : Fin 147) from (a1, a2, a3)))

theorem post_of71 {W : World} {F : In (71 : Fin 147) → Core pureSignature (Out (71 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (71 : Fin 147)} {w : Out (71 : Fin 147)}
    (hS : ConvEtaSpec W (fun a1 a2 a3 => atCursor F q (show In (71 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post71 W x w := by
  unfold Post71 ConvEtaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post71 {W : World} {F : In (71 : Fin 147) → Core pureSignature (Out (71 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post71 W x w) : ConvEtaSpec W (fun a1 a2 a3 => atCursor F q (show In (71 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvEtaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post71 W _ _ := h _ _ _ hF
  unfold Post71 ConvEtaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 72 (`conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once`): `ConvEtaClosureSpec` at one call. -/
def Post72 (W : World) (x : In (72 : Fin 147)) (w : Out (72 : Fin 147)) : Prop :=
  ConvEtaClosureSpec W (fun a1 a2 => point x w (show In (72 : Fin 147) from (a1, a2)))

theorem post_of72 {W : World} {F : In (72 : Fin 147) → Core pureSignature (Out (72 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (72 : Fin 147)} {w : Out (72 : Fin 147)}
    (hS : ConvEtaClosureSpec W (fun a1 a2 => atCursor F q (show In (72 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post72 W x w := by
  unfold Post72 ConvEtaClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post72 {W : World} {F : In (72 : Fin 147) → Core pureSignature (Out (72 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post72 W x w) : ConvEtaClosureSpec W (fun a1 a2 => atCursor F q (show In (72 : Fin 147) from (a1, a2))) := by
  unfold ConvEtaClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post72 W _ _ := h _ _ _ hF
  unfold Post72 ConvEtaClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 73 (`proof_irrelevant`): `ProofIrrelevantSpec` at one call. -/
def Post73 (W : World) (x : In (73 : Fin 147)) (w : Out (73 : Fin 147)) : Prop :=
  ProofIrrelevantSpec W (fun a1 a2 a3 => point x w (show In (73 : Fin 147) from (a1, a2, a3)))

theorem post_of73 {W : World} {F : In (73 : Fin 147) → Core pureSignature (Out (73 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (73 : Fin 147)} {w : Out (73 : Fin 147)}
    (hS : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor F q (show In (73 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post73 W x w := by
  unfold Post73 ProofIrrelevantSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post73 {W : World} {F : In (73 : Fin 147) → Core pureSignature (Out (73 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post73 W x w) : ProofIrrelevantSpec W (fun a1 a2 a3 => atCursor F q (show In (73 : Fin 147) from (a1, a2, a3))) := by
  unfold ProofIrrelevantSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post73 W _ _ := h _ _ _ hF
  unfold Post73 ProofIrrelevantSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 74 (`is_prop_type`): `IsPropTypeSpec` at one call. -/
def Post74 (W : World) (x : In (74 : Fin 147)) (w : Out (74 : Fin 147)) : Prop :=
  IsPropTypeSpec W (fun a1 a2 => point x w (show In (74 : Fin 147) from (a1, a2)))

theorem post_of74 {W : World} {F : In (74 : Fin 147) → Core pureSignature (Out (74 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (74 : Fin 147)} {w : Out (74 : Fin 147)}
    (hS : IsPropTypeSpec W (fun a1 a2 => atCursor F q (show In (74 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post74 W x w := by
  unfold Post74 IsPropTypeSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post74 {W : World} {F : In (74 : Fin 147) → Core pureSignature (Out (74 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post74 W x w) : IsPropTypeSpec W (fun a1 a2 => atCursor F q (show In (74 : Fin 147) from (a1, a2))) := by
  unfold IsPropTypeSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post74 W _ _ := h _ _ _ hF
  unfold Post74 IsPropTypeSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 75 (`is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once`): `IsPropTypeClosureSpec` at one call. -/
def Post75 (W : World) (x : In (75 : Fin 147)) (w : Out (75 : Fin 147)) : Prop :=
  IsPropTypeClosureSpec W (fun a1 a2 => point x w (show In (75 : Fin 147) from (a1, a2)))

theorem post_of75 {W : World} {F : In (75 : Fin 147) → Core pureSignature (Out (75 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (75 : Fin 147)} {w : Out (75 : Fin 147)}
    (hS : IsPropTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (75 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post75 W x w := by
  unfold Post75 IsPropTypeClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post75 {W : World} {F : In (75 : Fin 147) → Core pureSignature (Out (75 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post75 W x w) : IsPropTypeClosureSpec W (fun a1 a2 => atCursor F q (show In (75 : Fin 147) from (a1, a2))) := by
  unfold IsPropTypeClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post75 W _ _ := h _ _ _ hF
  unfold Post75 IsPropTypeClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 76 (`is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once`): `IsPropTypeInnerClosureSpec` at one call. -/
def Post76 (W : World) (x : In (76 : Fin 147)) (w : Out (76 : Fin 147)) : Prop :=
  IsPropTypeInnerClosureSpec W (fun a1 a2 => point x w (show In (76 : Fin 147) from (a1, a2)))

theorem post_of76 {W : World} {F : In (76 : Fin 147) → Core pureSignature (Out (76 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (76 : Fin 147)} {w : Out (76 : Fin 147)}
    (hS : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor F q (show In (76 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post76 W x w := by
  unfold Post76 IsPropTypeInnerClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post76 {W : World} {F : In (76 : Fin 147) → Core pureSignature (Out (76 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post76 W x w) : IsPropTypeInnerClosureSpec W (fun a1 a2 => atCursor F q (show In (76 : Fin 147) from (a1, a2))) := by
  unfold IsPropTypeInnerClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post76 W _ _ := h _ _ _ hF
  unfold Post76 IsPropTypeInnerClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 77 (`static_proof`): `StaticProofSpec` at one call. -/
def Post77 (W : World) (x : In (77 : Fin 147)) (w : Out (77 : Fin 147)) : Prop :=
  StaticProofSpec W (fun a1 a2 => point x w (show In (77 : Fin 147) from (a1, a2)))

theorem post_of77 {W : World} {F : In (77 : Fin 147) → Core pureSignature (Out (77 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (77 : Fin 147)} {w : Out (77 : Fin 147)}
    (hS : StaticProofSpec W (fun a1 a2 => atCursor F q (show In (77 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post77 W x w := by
  unfold Post77 StaticProofSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post77 {W : World} {F : In (77 : Fin 147) → Core pureSignature (Out (77 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post77 W x w) : StaticProofSpec W (fun a1 a2 => atCursor F q (show In (77 : Fin 147) from (a1, a2))) := by
  unfold StaticProofSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post77 W _ _ := h _ _ _ hF
  unfold Post77 StaticProofSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 78 (`signature`): `SignatureSpec` at one call. -/
def Post78 (W : World) (x : In (78 : Fin 147)) (w : Out (78 : Fin 147)) : Prop :=
  SignatureSpec W (fun a1 a2 => point x w (show In (78 : Fin 147) from (a1, a2)))

theorem post_of78 {W : World} {F : In (78 : Fin 147) → Core pureSignature (Out (78 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (78 : Fin 147)} {w : Out (78 : Fin 147)}
    (hS : SignatureSpec W (fun a1 a2 => atCursor F q (show In (78 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post78 W x w := by
  unfold Post78 SignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post78 {W : World} {F : In (78 : Fin 147) → Core pureSignature (Out (78 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post78 W x w) : SignatureSpec W (fun a1 a2 => atCursor F q (show In (78 : Fin 147) from (a1, a2))) := by
  unfold SignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post78 W _ _ := h _ _ _ hF
  unfold Post78 SignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 79 (`declared_signature`): `DeclaredSignatureSpec` at one call. -/
def Post79 (W : World) (x : In (79 : Fin 147)) (w : Out (79 : Fin 147)) : Prop :=
  DeclaredSignatureSpec W (fun a1 a2 => point x w (show In (79 : Fin 147) from (a1, a2)))

theorem post_of79 {W : World} {F : In (79 : Fin 147) → Core pureSignature (Out (79 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (79 : Fin 147)} {w : Out (79 : Fin 147)}
    (hS : DeclaredSignatureSpec W (fun a1 a2 => atCursor F q (show In (79 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post79 W x w := by
  unfold Post79 DeclaredSignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post79 {W : World} {F : In (79 : Fin 147) → Core pureSignature (Out (79 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post79 W x w) : DeclaredSignatureSpec W (fun a1 a2 => atCursor F q (show In (79 : Fin 147) from (a1, a2))) := by
  unfold DeclaredSignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post79 W _ _ := h _ _ _ hF
  unfold Post79 DeclaredSignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 80 (`telescope_signature`): `TelescopeSignatureSpec` at one call. -/
def Post80 (W : World) (x : In (80 : Fin 147)) (w : Out (80 : Fin 147)) : Prop :=
  TelescopeSignatureSpec W (fun a1 a2 a3 => point x w (show In (80 : Fin 147) from (a1, a2, a3)))

theorem post_of80 {W : World} {F : In (80 : Fin 147) → Core pureSignature (Out (80 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (80 : Fin 147)} {w : Out (80 : Fin 147)}
    (hS : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor F q (show In (80 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post80 W x w := by
  unfold Post80 TelescopeSignatureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post80 {W : World} {F : In (80 : Fin 147) → Core pureSignature (Out (80 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post80 W x w) : TelescopeSignatureSpec W (fun a1 a2 a3 => atCursor F q (show In (80 : Fin 147) from (a1, a2, a3))) := by
  unfold TelescopeSignatureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post80 W _ _ := h _ _ _ hF
  unfold Post80 TelescopeSignatureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 81 (`telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once`): `TelescopeSignatureClosureSpec` at one call. -/
def Post81 (W : World) (x : In (81 : Fin 147)) (w : Out (81 : Fin 147)) : Prop :=
  TelescopeSignatureClosureSpec W (fun a1 a2 => point x w (show In (81 : Fin 147) from (a1, a2)))

theorem post_of81 {W : World} {F : In (81 : Fin 147) → Core pureSignature (Out (81 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (81 : Fin 147)} {w : Out (81 : Fin 147)}
    (hS : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor F q (show In (81 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post81 W x w := by
  unfold Post81 TelescopeSignatureClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post81 {W : World} {F : In (81 : Fin 147) → Core pureSignature (Out (81 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post81 W x w) : TelescopeSignatureClosureSpec W (fun a1 a2 => atCursor F q (show In (81 : Fin 147) from (a1, a2))) := by
  unfold TelescopeSignatureClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post81 W _ _ := h _ _ _ hF
  unfold Post81 TelescopeSignatureClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 82 (`conv_delta`): `ConvStepSpec` at one call. -/
def Post82 (W : World) (x : In (82 : Fin 147)) (w : Out (82 : Fin 147)) : Prop :=
  ConvStepSpec W (fun a1 a2 a3 => point x w (show In (82 : Fin 147) from (a1, a2, a3)))

theorem post_of82 {W : World} {F : In (82 : Fin 147) → Core pureSignature (Out (82 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (82 : Fin 147)} {w : Out (82 : Fin 147)}
    (hS : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (82 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post82 W x w := by
  unfold Post82 ConvStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post82 {W : World} {F : In (82 : Fin 147) → Core pureSignature (Out (82 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post82 W x w) : ConvStepSpec W (fun a1 a2 a3 => atCursor F q (show In (82 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post82 W _ _ := h _ _ _ hF
  unfold Post82 ConvStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 83 (`conv_spines`): `ConvSpinesSpec` at one call. -/
def Post83 (W : World) (x : In (83 : Fin 147)) (w : Out (83 : Fin 147)) : Prop :=
  ConvSpinesSpec W (fun a1 a2 a3 => point x w (show In (83 : Fin 147) from (a1, a2, a3)))

theorem post_of83 {W : World} {F : In (83 : Fin 147) → Core pureSignature (Out (83 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (83 : Fin 147)} {w : Out (83 : Fin 147)}
    (hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In (83 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post83 W x w := by
  unfold Post83 ConvSpinesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post83 {W : World} {F : In (83 : Fin 147) → Core pureSignature (Out (83 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post83 W x w) : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In (83 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvSpinesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post83 W _ _ := h _ _ _ hF
  unfold Post83 ConvSpinesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 85 (`probe_spines`): `ConvSpinesSpec` at one call. -/
def Post85 (W : World) (x : In (85 : Fin 147)) (w : Out (85 : Fin 147)) : Prop :=
  ConvSpinesSpec W (fun a1 a2 a3 => point x w (show In (85 : Fin 147) from (a1, a2, a3)))

theorem post_of85 {W : World} {F : In (85 : Fin 147) → Core pureSignature (Out (85 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (85 : Fin 147)} {w : Out (85 : Fin 147)}
    (hS : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In (85 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post85 W x w := by
  unfold Post85 ConvSpinesSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post85 {W : World} {F : In (85 : Fin 147) → Core pureSignature (Out (85 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post85 W x w) : ConvSpinesSpec W (fun a1 a2 a3 => atCursor F q (show In (85 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvSpinesSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post85 W _ _ := h _ _ _ hF
  unfold Post85 ConvSpinesSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 87 (`congruent`): `CongruentSpec` at one call. -/
def Post87 (W : World) (x : In (87 : Fin 147)) (w : Out (87 : Fin 147)) : Prop :=
  CongruentSpec W (fun a1 a2 a3 a4 => point x w (show In (87 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of87 {W : World} {F : In (87 : Fin 147) → Core pureSignature (Out (87 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (87 : Fin 147)} {w : Out (87 : Fin 147)}
    (hS : CongruentSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (87 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post87 W x w := by
  unfold Post87 CongruentSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post87 {W : World} {F : In (87 : Fin 147) → Core pureSignature (Out (87 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post87 W x w) : CongruentSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (87 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold CongruentSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post87 W _ _ := h _ _ _ hF
  unfold Post87 CongruentSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 88 (`congruent_step`): `CongruentBodySpec` at one call. -/
def Post88 (W : World) (x : In (88 : Fin 147)) (w : Out (88 : Fin 147)) : Prop :=
  CongruentBodySpec W (fun a1 a2 a3 a4 => point x w (show In (88 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of88 {W : World} {F : In (88 : Fin 147) → Core pureSignature (Out (88 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (88 : Fin 147)} {w : Out (88 : Fin 147)}
    (hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (88 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post88 W x w := by
  unfold Post88 CongruentBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post88 {W : World} {F : In (88 : Fin 147) → Core pureSignature (Out (88 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post88 W x w) : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (88 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold CongruentBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post88 W _ _ := h _ _ _ hF
  unfold Post88 CongruentBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 89 (`under01Boolcongruent_stepclosure`): `UnderCongruentStepSpec` at one call. -/
def Post89 (W : World) (x : In (89 : Fin 147)) (w : Out (89 : Fin 147)) : Prop :=
  UnderCongruentStepSpec W (fun a1 a2 a3 => point x w (show In (89 : Fin 147) from (a1, a2, a3)))

theorem post_of89 {W : World} {F : In (89 : Fin 147) → Core pureSignature (Out (89 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (89 : Fin 147)} {w : Out (89 : Fin 147)}
    (hS : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor F q (show In (89 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post89 W x w := by
  unfold Post89 UnderCongruentStepSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post89 {W : World} {F : In (89 : Fin 147) → Core pureSignature (Out (89 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post89 W x w) : UnderCongruentStepSpec W (fun a1 a2 a3 => atCursor F q (show In (89 : Fin 147) from (a1, a2, a3))) := by
  unfold UnderCongruentStepSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post89 W _ _ := h _ _ _ hF
  unfold Post89 UnderCongruentStepSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 90 (`congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once`): `CongruentStepClosureSpec` at one call. -/
def Post90 (W : World) (x : In (90 : Fin 147)) (w : Out (90 : Fin 147)) : Prop :=
  CongruentStepClosureSpec W (fun a1 a2 => point x w (show In (90 : Fin 147) from (a1, a2)))

theorem post_of90 {W : World} {F : In (90 : Fin 147) → Core pureSignature (Out (90 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (90 : Fin 147)} {w : Out (90 : Fin 147)}
    (hS : CongruentStepClosureSpec W (fun a1 a2 => atCursor F q (show In (90 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post90 W x w := by
  unfold Post90 CongruentStepClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post90 {W : World} {F : In (90 : Fin 147) → Core pureSignature (Out (90 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post90 W x w) : CongruentStepClosureSpec W (fun a1 a2 => atCursor F q (show In (90 : Fin 147) from (a1, a2))) := by
  unfold CongruentStepClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post90 W _ _ := h _ _ _ hF
  unfold Post90 CongruentStepClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 91 (`congruent_body`): `CongruentBodySpec` at one call. -/
def Post91 (W : World) (x : In (91 : Fin 147)) (w : Out (91 : Fin 147)) : Prop :=
  CongruentBodySpec W (fun a1 a2 a3 a4 => point x w (show In (91 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of91 {W : World} {F : In (91 : Fin 147) → Core pureSignature (Out (91 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (91 : Fin 147)} {w : Out (91 : Fin 147)}
    (hS : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (91 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post91 W x w := by
  unfold Post91 CongruentBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post91 {W : World} {F : In (91 : Fin 147) → Core pureSignature (Out (91 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post91 W x w) : CongruentBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (91 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold CongruentBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post91 W _ _ := h _ _ _ hF
  unfold Post91 CongruentBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 93 (`conv_pis`): `ConvPisSpec` at one call. -/
def Post93 (W : World) (x : In (93 : Fin 147)) (w : Out (93 : Fin 147)) : Prop :=
  ConvPisSpec W (fun a1 a2 a3 => point x w (show In (93 : Fin 147) from (a1, a2, a3)))

theorem post_of93 {W : World} {F : In (93 : Fin 147) → Core pureSignature (Out (93 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (93 : Fin 147)} {w : Out (93 : Fin 147)}
    (hS : ConvPisSpec W (fun a1 a2 a3 => atCursor F q (show In (93 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post93 W x w := by
  unfold Post93 ConvPisSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post93 {W : World} {F : In (93 : Fin 147) → Core pureSignature (Out (93 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post93 W x w) : ConvPisSpec W (fun a1 a2 a3 => atCursor F q (show In (93 : Fin 147) from (a1, a2, a3))) := by
  unfold ConvPisSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post93 W _ _ := h _ _ _ hF
  unfold Post93 ConvPisSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 94 (`conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut`): `ConvPisClosureSpec` at one call. -/
def Post94 (W : World) (x : In (94 : Fin 147)) (w : Out (94 : Fin 147)) : Prop :=
  ConvPisClosureSpec W (fun a1 a2 => point x w (show In (94 : Fin 147) from (a1, a2)))

theorem post_of94 {W : World} {F : In (94 : Fin 147) → Core pureSignature (Out (94 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (94 : Fin 147)} {w : Out (94 : Fin 147)}
    (hS : ConvPisClosureSpec W (fun a1 a2 => atCursor F q (show In (94 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post94 W x w := by
  unfold Post94 ConvPisClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post94 {W : World} {F : In (94 : Fin 147) → Core pureSignature (Out (94 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post94 W x w) : ConvPisClosureSpec W (fun a1 a2 => atCursor F q (show In (94 : Fin 147) from (a1, a2))) := by
  unfold ConvPisClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post94 W _ _ := h _ _ _ hF
  unfold Post94 ConvPisClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 95 (`conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop`): `ConvPisLoopSpec` at one call. -/
def Post95 (W : World) (x : In (95 : Fin 147)) (w : Out (95 : Fin 147)) : Prop :=
  ConvPisLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (95 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of95 {W : World} {F : In (95 : Fin 147) → Core pureSignature (Out (95 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (95 : Fin 147)} {w : Out (95 : Fin 147)}
    (hS : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (95 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post95 W x w := by
  unfold Post95 ConvPisLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post95 {W : World} {F : In (95 : Fin 147) → Core pureSignature (Out (95 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post95 W x w) : ConvPisLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (95 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ConvPisLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post95 W _ _ := h _ _ _ hF
  unfold Post95 ConvPisLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 96 (`infer_compound_loop1_loop1`): `InferCompoundLoop1Loop1Spec` at one call. -/
def Post96 (W : World) (x : In (96 : Fin 147)) (w : Out (96 : Fin 147)) : Prop :=
  InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => point x w (show In (96 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))

theorem post_of96 {W : World} {F : In (96 : Fin 147) → Core pureSignature (Out (96 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (96 : Fin 147)} {w : Out (96 : Fin 147)}
    (hS : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor F q (show In (96 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43)))) (hF : F x q = ok (w, mid)) : Post96 W x w := by
  unfold Post96 InferCompoundLoop1Loop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post96 {W : World} {F : In (96 : Fin 147) → Core pureSignature (Out (96 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post96 W x w) : InferCompoundLoop1Loop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 => atCursor F q (show In (96 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43))) := by
  unfold InferCompoundLoop1Loop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post96 W _ _ := h _ _ _ hF
  unfold Post96 InferCompoundLoop1Loop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 97 (`check_argument`): `CheckArgumentSpec` at one call. -/
def Post97 (W : World) (x : In (97 : Fin 147)) (w : Out (97 : Fin 147)) : Prop :=
  CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => point x w (show In (97 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7)))

theorem post_of97 {W : World} {F : In (97 : Fin 147) → Core pureSignature (Out (97 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (97 : Fin 147)} {w : Out (97 : Fin 147)}
    (hS : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In (97 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7)))) (hF : F x q = ok (w, mid)) : Post97 W x w := by
  unfold Post97 CheckArgumentSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post97 {W : World} {F : In (97 : Fin 147) → Core pureSignature (Out (97 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post97 W x w) : CheckArgumentSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In (97 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7))) := by
  unfold CheckArgumentSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post97 W _ _ := h _ _ _ hF
  unfold Post97 CheckArgumentSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 98 (`infer_compound_loop0`): `InferCompoundLoop0Spec` at one call. -/
def Post98 (W : World) (x : In (98 : Fin 147)) (w : Out (98 : Fin 147)) : Prop :=
  InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => point x w (show In (98 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15)))

theorem post_of98 {W : World} {F : In (98 : Fin 147) → Core pureSignature (Out (98 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (98 : Fin 147)} {w : Out (98 : Fin 147)}
    (hS : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor F q (show In (98 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15)))) (hF : F x q = ok (w, mid)) : Post98 W x w := by
  unfold Post98 InferCompoundLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post98 {W : World} {F : In (98 : Fin 147) → Core pureSignature (Out (98 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post98 W x w) : InferCompoundLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => atCursor F q (show In (98 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15))) := by
  unfold InferCompoundLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post98 W _ _ := h _ _ _ hF
  unfold Post98 InferCompoundLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 99 (`infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once`): `UnderInferFullClosureSpec` at one call. -/
def Post99 (W : World) (x : In (99 : Fin 147)) (w : Out (99 : Fin 147)) : Prop :=
  UnderInferFullClosureSpec W (fun a1 a2 => point x w (show In (99 : Fin 147) from (a1, a2)))

theorem post_of99 {W : World} {F : In (99 : Fin 147) → Core pureSignature (Out (99 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (99 : Fin 147)} {w : Out (99 : Fin 147)}
    (hS : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (99 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post99 W x w := by
  unfold Post99 UnderInferFullClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post99 {W : World} {F : In (99 : Fin 147) → Core pureSignature (Out (99 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post99 W x w) : UnderInferFullClosureSpec W (fun a1 a2 => atCursor F q (show In (99 : Fin 147) from (a1, a2))) := by
  unfold UnderInferFullClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post99 W _ _ := h _ _ _ hF
  unfold Post99 UnderInferFullClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 100 (`infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once`): `InferCompoundClosureFnSpec` at one call. -/
def Post100 (W : World) (x : In (100 : Fin 147)) (w : Out (100 : Fin 147)) : Prop :=
  InferCompoundClosureFnSpec W (fun a1 a2 => point x w (show In (100 : Fin 147) from (a1, a2)))

theorem post_of100 {W : World} {F : In (100 : Fin 147) → Core pureSignature (Out (100 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (100 : Fin 147)} {w : Out (100 : Fin 147)}
    (hS : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In (100 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post100 W x w := by
  unfold Post100 InferCompoundClosureFnSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post100 {W : World} {F : In (100 : Fin 147) → Core pureSignature (Out (100 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post100 W x w) : InferCompoundClosureFnSpec W (fun a1 a2 => atCursor F q (show In (100 : Fin 147) from (a1, a2))) := by
  unfold InferCompoundClosureFnSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post100 W _ _ := h _ _ _ hF
  unfold Post100 InferCompoundClosureFnSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 101 (`infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once`): `InferClosureSpec` at one call. -/
def Post101 (W : World) (x : In (101 : Fin 147)) (w : Out (101 : Fin 147)) : Prop :=
  InferClosureSpec W (fun a1 a2 => point x w (show In (101 : Fin 147) from (a1, a2)))

theorem post_of101 {W : World} {F : In (101 : Fin 147) → Core pureSignature (Out (101 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (101 : Fin 147)} {w : Out (101 : Fin 147)}
    (hS : InferClosureSpec W (fun a1 a2 => atCursor F q (show In (101 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post101 W x w := by
  unfold Post101 InferClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post101 {W : World} {F : In (101 : Fin 147) → Core pureSignature (Out (101 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post101 W x w) : InferClosureSpec W (fun a1 a2 => atCursor F q (show In (101 : Fin 147) from (a1, a2))) := by
  unfold InferClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post101 W _ _ := h _ _ _ hF
  unfold Post101 InferClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 102 (`projection_type_loop0_loop0`): `ProjTypeLoop0Loop0Spec` at one call. -/
def Post102 (W : World) (x : In (102 : Fin 147)) (w : Out (102 : Fin 147)) : Prop :=
  ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => point x w (show In (102 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57)))

theorem post_of102 {W : World} {F : In (102 : Fin 147) → Core pureSignature (Out (102 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (102 : Fin 147)} {w : Out (102 : Fin 147)}
    (hS : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor F q (show In (102 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57)))) (hF : F x q = ok (w, mid)) : Post102 W x w := by
  unfold Post102 ProjTypeLoop0Loop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post102 {W : World} {F : In (102 : Fin 147) → Core pureSignature (Out (102 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post102 W x w) : ProjTypeLoop0Loop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 => atCursor F q (show In (102 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57))) := by
  unfold ProjTypeLoop0Loop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post102 W _ _ := h _ _ _ hF
  unfold Post102 ProjTypeLoop0Loop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 103 (`eval_let`): `EvalLetSpec` at one call. -/
def Post103 (W : World) (x : In (103 : Fin 147)) (w : Out (103 : Fin 147)) : Prop :=
  EvalLetSpec W (fun a1 a2 a3 a4 => point x w (show In (103 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of103 {W : World} {F : In (103 : Fin 147) → Core pureSignature (Out (103 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (103 : Fin 147)} {w : Out (103 : Fin 147)}
    (hS : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (103 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post103 W x w := by
  unfold Post103 EvalLetSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post103 {W : World} {F : In (103 : Fin 147) → Core pureSignature (Out (103 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post103 W x w) : EvalLetSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (103 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalLetSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post103 W _ _ := h _ _ _ hF
  unfold Post103 EvalLetSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 104 (`eval_let_loop`): `EvalLetLoopSpec` at one call. -/
def Post104 (W : World) (x : In (104 : Fin 147)) (w : Out (104 : Fin 147)) : Prop :=
  EvalLetLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (104 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of104 {W : World} {F : In (104 : Fin 147) → Core pureSignature (Out (104 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (104 : Fin 147)} {w : Out (104 : Fin 147)}
    (hS : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (104 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post104 W x w := by
  unfold Post104 EvalLetLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post104 {W : World} {F : In (104 : Fin 147) → Core pureSignature (Out (104 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post104 W x w) : EvalLetLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (104 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalLetLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post104 W _ _ := h _ _ _ hF
  unfold Post104 EvalLetLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 105 (`eval_app`): `EvalAppSpec` at one call. -/
def Post105 (W : World) (x : In (105 : Fin 147)) (w : Out (105 : Fin 147)) : Prop :=
  EvalAppSpec W (fun a1 a2 a3 a4 => point x w (show In (105 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of105 {W : World} {F : In (105 : Fin 147) → Core pureSignature (Out (105 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (105 : Fin 147)} {w : Out (105 : Fin 147)}
    (hS : EvalAppSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (105 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post105 W x w := by
  unfold Post105 EvalAppSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post105 {W : World} {F : In (105 : Fin 147) → Core pureSignature (Out (105 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post105 W x w) : EvalAppSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (105 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold EvalAppSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post105 W _ _ := h _ _ _ hF
  unfold Post105 EvalAppSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 106 (`eval_app_loop5`): `EvalAppLoop5Spec` at one call. -/
def Post106 (W : World) (x : In (106 : Fin 147)) (w : Out (106 : Fin 147)) : Prop :=
  EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => point x w (show In (106 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)))

theorem post_of106 {W : World} {F : In (106 : Fin 147) → Core pureSignature (Out (106 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (106 : Fin 147)} {w : Out (106 : Fin 147)}
    (hS : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor F q (show In (106 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)))) (hF : F x q = ok (w, mid)) : Post106 W x w := by
  unfold Post106 EvalAppLoop5Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post106 {W : World} {F : In (106 : Fin 147) → Core pureSignature (Out (106 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post106 W x w) : EvalAppLoop5Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => atCursor F q (show In (106 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16))) := by
  unfold EvalAppLoop5Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post106 W _ _ := h _ _ _ hF
  unfold Post106 EvalAppLoop5Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 107 (`eval_lam_args`): `EvalLamArgsSpec` at one call. -/
def Post107 (W : World) (x : In (107 : Fin 147)) (w : Out (107 : Fin 147)) : Prop :=
  EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => point x w (show In (107 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7)))

theorem post_of107 {W : World} {F : In (107 : Fin 147) → Core pureSignature (Out (107 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (107 : Fin 147)} {w : Out (107 : Fin 147)}
    (hS : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In (107 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7)))) (hF : F x q = ok (w, mid)) : Post107 W x w := by
  unfold Post107 EvalLamArgsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post107 {W : World} {F : In (107 : Fin 147) → Core pureSignature (Out (107 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post107 W x w) : EvalLamArgsSpec W (fun a1 a2 a3 a4 a5 a6 a7 => atCursor F q (show In (107 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7))) := by
  unfold EvalLamArgsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post107 W _ _ := h _ _ _ hF
  unfold Post107 EvalLamArgsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 108 (`eval_lam_args_loop0`): `EvalLamArgsLoopSpec` at one call. -/
def Post108 (W : World) (x : In (108 : Fin 147)) (w : Out (108 : Fin 147)) : Prop :=
  EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => point x w (show In (108 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))

theorem post_of108 {W : World} {F : In (108 : Fin 147) → Core pureSignature (Out (108 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (108 : Fin 147)} {w : Out (108 : Fin 147)}
    (hS : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In (108 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)))) (hF : F x q = ok (w, mid)) : Post108 W x w := by
  unfold Post108 EvalLamArgsLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post108 {W : World} {F : In (108 : Fin 147) → Core pureSignature (Out (108 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post108 W x w) : EvalLamArgsLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => atCursor F q (show In (108 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) := by
  unfold EvalLamArgsLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post108 W _ _ := h _ _ _ hF
  unfold Post108 EvalLamArgsLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 109 (`eval_app_loop5_loop3`): `EvalAppLoop5Inner3Spec` at one call. -/
def Post109 (W : World) (x : In (109 : Fin 147)) (w : Out (109 : Fin 147)) : Prop :=
  EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => point x w (show In (109 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27)))

theorem post_of109 {W : World} {F : In (109 : Fin 147) → Core pureSignature (Out (109 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (109 : Fin 147)} {w : Out (109 : Fin 147)}
    (hS : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor F q (show In (109 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27)))) (hF : F x q = ok (w, mid)) : Post109 W x w := by
  unfold Post109 EvalAppLoop5Inner3Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post109 {W : World} {F : In (109 : Fin 147) → Core pureSignature (Out (109 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post109 W x w) : EvalAppLoop5Inner3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => atCursor F q (show In (109 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27))) := by
  unfold EvalAppLoop5Inner3Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post109 W _ _ := h _ _ _ hF
  unfold Post109 EvalAppLoop5Inner3Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 110 (`eval_app_loop5_loop2`): `EvalAppLoop5Inner2Spec` at one call. -/
def Post110 (W : World) (x : In (110 : Fin 147)) (w : Out (110 : Fin 147)) : Prop :=
  EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => point x w (show In (110 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29)))

theorem post_of110 {W : World} {F : In (110 : Fin 147) → Core pureSignature (Out (110 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (110 : Fin 147)} {w : Out (110 : Fin 147)}
    (hS : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor F q (show In (110 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29)))) (hF : F x q = ok (w, mid)) : Post110 W x w := by
  unfold Post110 EvalAppLoop5Inner2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post110 {W : World} {F : In (110 : Fin 147) → Core pureSignature (Out (110 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post110 W x w) : EvalAppLoop5Inner2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => atCursor F q (show In (110 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29))) := by
  unfold EvalAppLoop5Inner2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post110 W _ _ := h _ _ _ hF
  unfold Post110 EvalAppLoop5Inner2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 111 (`eval_app_loop5_loop1`): `EvalAppLoop5Inner1Spec` at one call. -/
def Post111 (W : World) (x : In (111 : Fin 147)) (w : Out (111 : Fin 147)) : Prop :=
  EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => point x w (show In (111 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28)))

theorem post_of111 {W : World} {F : In (111 : Fin 147) → Core pureSignature (Out (111 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (111 : Fin 147)} {w : Out (111 : Fin 147)}
    (hS : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor F q (show In (111 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28)))) (hF : F x q = ok (w, mid)) : Post111 W x w := by
  unfold Post111 EvalAppLoop5Inner1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post111 {W : World} {F : In (111 : Fin 147) → Core pureSignature (Out (111 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post111 W x w) : EvalAppLoop5Inner1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => atCursor F q (show In (111 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28))) := by
  unfold EvalAppLoop5Inner1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post111 W _ _ := h _ _ _ hF
  unfold Post111 EvalAppLoop5Inner1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 112 (`eval_app_loop5_loop0`): `EvalAppLoop5Inner0Spec` at one call. -/
def Post112 (W : World) (x : In (112 : Fin 147)) (w : Out (112 : Fin 147)) : Prop :=
  EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => point x w (show In (112 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35)))

theorem post_of112 {W : World} {F : In (112 : Fin 147) → Core pureSignature (Out (112 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (112 : Fin 147)} {w : Out (112 : Fin 147)}
    (hS : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor F q (show In (112 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35)))) (hF : F x q = ok (w, mid)) : Post112 W x w := by
  unfold Post112 EvalAppLoop5Inner0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post112 {W : World} {F : In (112 : Fin 147) → Core pureSignature (Out (112 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post112 W x w) : EvalAppLoop5Inner0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 => atCursor F q (show In (112 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35))) := by
  unfold EvalAppLoop5Inner0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post112 W _ _ := h _ _ _ hF
  unfold Post112 EvalAppLoop5Inner0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 113 (`eval_app_loop4`): `EvalAppLoop4Spec` at one call. -/
def Post113 (W : World) (x : In (113 : Fin 147)) (w : Out (113 : Fin 147)) : Prop :=
  EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => point x w (show In (113 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8)))

theorem post_of113 {W : World} {F : In (113 : Fin 147) → Core pureSignature (Out (113 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (113 : Fin 147)} {w : Out (113 : Fin 147)}
    (hS : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor F q (show In (113 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8)))) (hF : F x q = ok (w, mid)) : Post113 W x w := by
  unfold Post113 EvalAppLoop4Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post113 {W : World} {F : In (113 : Fin 147) → Core pureSignature (Out (113 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post113 W x w) : EvalAppLoop4Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor F q (show In (113 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8))) := by
  unfold EvalAppLoop4Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post113 W _ _ := h _ _ _ hF
  unfold Post113 EvalAppLoop4Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 114 (`eval_app_loop3`): `EvalAppLoop3Spec` at one call. -/
def Post114 (W : World) (x : In (114 : Fin 147)) (w : Out (114 : Fin 147)) : Prop :=
  EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In (114 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

theorem post_of114 {W : World} {F : In (114 : Fin 147) → Core pureSignature (Out (114 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (114 : Fin 147)} {w : Out (114 : Fin 147)}
    (hS : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (114 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post114 W x w := by
  unfold Post114 EvalAppLoop3Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post114 {W : World} {F : In (114 : Fin 147) → Core pureSignature (Out (114 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post114 W x w) : EvalAppLoop3Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (114 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold EvalAppLoop3Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post114 W _ _ := h _ _ _ hF
  unfold Post114 EvalAppLoop3Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 115 (`eval_app_loop2`): `EvalAppLoop2Spec` at one call. -/
def Post115 (W : World) (x : In (115 : Fin 147)) (w : Out (115 : Fin 147)) : Prop :=
  EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => point x w (show In (115 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))

theorem post_of115 {W : World} {F : In (115 : Fin 147) → Core pureSignature (Out (115 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (115 : Fin 147)} {w : Out (115 : Fin 147)}
    (hS : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (115 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9)))) (hF : F x q = ok (w, mid)) : Post115 W x w := by
  unfold Post115 EvalAppLoop2Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post115 {W : World} {F : In (115 : Fin 147) → Core pureSignature (Out (115 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post115 W x w) : EvalAppLoop2Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 => atCursor F q (show In (115 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9))) := by
  unfold EvalAppLoop2Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post115 W _ _ := h _ _ _ hF
  unfold Post115 EvalAppLoop2Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 116 (`eval_app_loop1`): `EvalAppLoop1Spec` at one call. -/
def Post116 (W : World) (x : In (116 : Fin 147)) (w : Out (116 : Fin 147)) : Prop :=
  EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => point x w (show In (116 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))

theorem post_of116 {W : World} {F : In (116 : Fin 147) → Core pureSignature (Out (116 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (116 : Fin 147)} {w : Out (116 : Fin 147)}
    (hS : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In (116 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))) (hF : F x q = ok (w, mid)) : Post116 W x w := by
  unfold Post116 EvalAppLoop1Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post116 {W : World} {F : In (116 : Fin 147) → Core pureSignature (Out (116 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post116 W x w) : EvalAppLoop1Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In (116 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) := by
  unfold EvalAppLoop1Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post116 W _ _ := h _ _ _ hF
  unfold Post116 EvalAppLoop1Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 117 (`eval_app_loop0`): `EvalAppLoop0Spec` at one call. -/
def Post117 (W : World) (x : In (117 : Fin 147)) (w : Out (117 : Fin 147)) : Prop :=
  EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => point x w (show In (117 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))

theorem post_of117 {W : World} {F : In (117 : Fin 147) → Core pureSignature (Out (117 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (117 : Fin 147)} {w : Out (117 : Fin 147)}
    (hS : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In (117 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34)))) (hF : F x q = ok (w, mid)) : Post117 W x w := by
  unfold Post117 EvalAppLoop0Spec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post117 {W : World} {F : In (117 : Fin 147) → Core pureSignature (Out (117 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post117 W x w) : EvalAppLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 => atCursor F q (show In (117 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34))) := by
  unfold EvalAppLoop0Spec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post117 W _ _ := h _ _ _ hF
  unfold Post117 EvalAppLoop0Spec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 118 (`Kernel.nbe.reduction.Engine.scoped_eval`): `ScopedEvalSpec` at one call. -/
def Post118 (W : World) (x : In (118 : Fin 147)) (w : Out (118 : Fin 147)) : Prop :=
  ScopedEvalSpec W (fun a1 a2 a3 a4 => point x w (show In (118 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of118 {W : World} {F : In (118 : Fin 147) → Core pureSignature (Out (118 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (118 : Fin 147)} {w : Out (118 : Fin 147)}
    (hS : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (118 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post118 W x w := by
  unfold Post118 ScopedEvalSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post118 {W : World} {F : In (118 : Fin 147) → Core pureSignature (Out (118 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post118 W x w) : ScopedEvalSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (118 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ScopedEvalSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post118 W _ _ := h _ _ _ hF
  unfold Post118 ScopedEvalSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 119 (`Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once`): `EvalClosurePackedSpec` at one call. -/
def Post119 (W : World) (x : In (119 : Fin 147)) (w : Out (119 : Fin 147)) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In (119 : Fin 147) from (a1, a2)))

theorem post_of119 {W : World} {F : In (119 : Fin 147) → Core pureSignature (Out (119 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (119 : Fin 147)} {w : Out (119 : Fin 147)}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (119 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post119 W x w := by
  unfold Post119 EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post119 {W : World} {F : In (119 : Fin 147) → Core pureSignature (Out (119 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post119 W x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (119 : Fin 147) from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post119 W _ _ := h _ _ _ hF
  unfold Post119 EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 120 (`eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once`): `EvalClosurePackedSpec` at one call. -/
def Post120 (W : World) (x : In (120 : Fin 147)) (w : Out (120 : Fin 147)) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In (120 : Fin 147) from (a1, a2)))

theorem post_of120 {W : World} {F : In (120 : Fin 147) → Core pureSignature (Out (120 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (120 : Fin 147)} {w : Out (120 : Fin 147)}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (120 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post120 W x w := by
  unfold Post120 EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post120 {W : World} {F : In (120 : Fin 147) → Core pureSignature (Out (120 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post120 W x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (120 : Fin 147) from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post120 W _ _ := h _ _ _ hF
  unfold Post120 EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 121 (`eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once`): `EvalClosurePackedSpec` at one call. -/
def Post121 (W : World) (x : In (121 : Fin 147)) (w : Out (121 : Fin 147)) : Prop :=
  EvalClosurePackedSpec W (fun a1 a2 => point x w (show In (121 : Fin 147) from (a1, a2)))

theorem post_of121 {W : World} {F : In (121 : Fin 147) → Core pureSignature (Out (121 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (121 : Fin 147)} {w : Out (121 : Fin 147)}
    (hS : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (121 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post121 W x w := by
  unfold Post121 EvalClosurePackedSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post121 {W : World} {F : In (121 : Fin 147) → Core pureSignature (Out (121 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post121 W x w) : EvalClosurePackedSpec W (fun a1 a2 => atCursor F q (show In (121 : Fin 147) from (a1, a2))) := by
  unfold EvalClosurePackedSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post121 W _ _ := h _ _ _ hF
  unfold Post121 EvalClosurePackedSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 122 (`same_family_instance`): `SameFamilySpec` at one call. -/
def Post122 (W : World) (x : In (122 : Fin 147)) (w : Out (122 : Fin 147)) : Prop :=
  SameFamilySpec W (fun a1 a2 a3 => point x w (show In (122 : Fin 147) from (a1, a2, a3)))

theorem post_of122 {W : World} {F : In (122 : Fin 147) → Core pureSignature (Out (122 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (122 : Fin 147)} {w : Out (122 : Fin 147)}
    (hS : SameFamilySpec W (fun a1 a2 a3 => atCursor F q (show In (122 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post122 W x w := by
  unfold Post122 SameFamilySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post122 {W : World} {F : In (122 : Fin 147) → Core pureSignature (Out (122 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post122 W x w) : SameFamilySpec W (fun a1 a2 a3 => atCursor F q (show In (122 : Fin 147) from (a1, a2, a3))) := by
  unfold SameFamilySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post122 W _ _ := h _ _ _ hF
  unfold Post122 SameFamilySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 124 (`major_premise`): `MajorPremiseSpec` at one call. -/
def Post124 (W : World) (x : In (124 : Fin 147)) (w : Out (124 : Fin 147)) : Prop :=
  MajorPremiseSpec W (fun a1 a2 a3 a4 => point x w (show In (124 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of124 {W : World} {F : In (124 : Fin 147) → Core pureSignature (Out (124 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (124 : Fin 147)} {w : Out (124 : Fin 147)}
    (hS : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (124 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post124 W x w := by
  unfold Post124 MajorPremiseSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post124 {W : World} {F : In (124 : Fin 147) → Core pureSignature (Out (124 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post124 W x w) : MajorPremiseSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (124 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold MajorPremiseSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post124 W _ _ := h _ _ _ hF
  unfold Post124 MajorPremiseSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 125 (`major_premise_loop`): `MajorPremiseLoopSpec` at one call. -/
def Post125 (W : World) (x : In (125 : Fin 147)) (w : Out (125 : Fin 147)) : Prop :=
  MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (125 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of125 {W : World} {F : In (125 : Fin 147) → Core pureSignature (Out (125 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (125 : Fin 147)} {w : Out (125 : Fin 147)}
    (hS : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (125 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post125 W x w := by
  unfold Post125 MajorPremiseLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post125 {W : World} {F : In (125 : Fin 147) → Core pureSignature (Out (125 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post125 W x w) : MajorPremiseLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (125 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold MajorPremiseLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post125 W _ _ := h _ _ _ hF
  unfold Post125 MajorPremiseLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 126 (`iota`): `IotaSpec` at one call. -/
def Post126 (W : World) (x : In (126 : Fin 147)) (w : Out (126 : Fin 147)) : Prop :=
  IotaSpec W (fun a1 a2 a3 a4 => point x w (show In (126 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of126 {W : World} {F : In (126 : Fin 147) → Core pureSignature (Out (126 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (126 : Fin 147)} {w : Out (126 : Fin 147)}
    (hS : IotaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (126 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post126 W x w := by
  unfold Post126 IotaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post126 {W : World} {F : In (126 : Fin 147) → Core pureSignature (Out (126 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post126 W x w) : IotaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (126 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold IotaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post126 W _ _ := h _ _ _ hF
  unfold Post126 IotaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 127 (`constructor_of_family`): `ConstructorOfFamilySpec` at one call. -/
def Post127 (W : World) (x : In (127 : Fin 147)) (w : Out (127 : Fin 147)) : Prop :=
  ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (127 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of127 {W : World} {F : In (127 : Fin 147) → Core pureSignature (Out (127 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (127 : Fin 147)} {w : Out (127 : Fin 147)}
    (hS : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (127 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post127 W x w := by
  unfold Post127 ConstructorOfFamilySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post127 {W : World} {F : In (127 : Fin 147) → Core pureSignature (Out (127 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post127 W x w) : ConstructorOfFamilySpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (127 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold ConstructorOfFamilySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post127 W _ _ := h _ _ _ hF
  unfold Post127 ConstructorOfFamilySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 129 (`structure_eta`): `StructureEtaSpec` at one call. -/
def Post129 (W : World) (x : In (129 : Fin 147)) (w : Out (129 : Fin 147)) : Prop :=
  StructureEtaSpec W (fun a1 a2 a3 a4 => point x w (show In (129 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of129 {W : World} {F : In (129 : Fin 147) → Core pureSignature (Out (129 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (129 : Fin 147)} {w : Out (129 : Fin 147)}
    (hS : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (129 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post129 W x w := by
  unfold Post129 StructureEtaSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post129 {W : World} {F : In (129 : Fin 147) → Core pureSignature (Out (129 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post129 W x w) : StructureEtaSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (129 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold StructureEtaSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post129 W _ _ := h _ _ _ hF
  unfold Post129 StructureEtaSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 130 (`structure_eta_loop`): `StructureEtaLoopSpec` at one call. -/
def Post130 (W : World) (x : In (130 : Fin 147)) (w : Out (130 : Fin 147)) : Prop :=
  StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => point x w (show In (130 : Fin 147) from (a1, a2, a3, a4, a5)))

theorem post_of130 {W : World} {F : In (130 : Fin 147) → Core pureSignature (Out (130 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (130 : Fin 147)} {w : Out (130 : Fin 147)}
    (hS : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (130 : Fin 147) from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post130 W x w := by
  unfold Post130 StructureEtaLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post130 {W : World} {F : In (130 : Fin 147) → Core pureSignature (Out (130 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post130 W x w) : StructureEtaLoopSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (130 : Fin 147) from (a1, a2, a3, a4, a5))) := by
  unfold StructureEtaLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post130 W _ _ := h _ _ _ hF
  unfold Post130 StructureEtaLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 131 (`proof_only_structure`): `ProofOnlySpec` at one call. -/
def Post131 (W : World) (x : In (131 : Fin 147)) (w : Out (131 : Fin 147)) : Prop :=
  ProofOnlySpec W (fun a1 a2 a3 a4 => point x w (show In (131 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of131 {W : World} {F : In (131 : Fin 147) → Core pureSignature (Out (131 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (131 : Fin 147)} {w : Out (131 : Fin 147)}
    (hS : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (131 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post131 W x w := by
  unfold Post131 ProofOnlySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post131 {W : World} {F : In (131 : Fin 147) → Core pureSignature (Out (131 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post131 W x w) : ProofOnlySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (131 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ProofOnlySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post131 W _ _ := h _ _ _ hF
  unfold Post131 ProofOnlySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 132 (`proof_only_structure_loop`): `ProofOnlyLoopSpec` at one call. -/
def Post132 (W : World) (x : In (132 : Fin 147)) (w : Out (132 : Fin 147)) : Prop :=
  ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (132 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of132 {W : World} {F : In (132 : Fin 147) → Core pureSignature (Out (132 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (132 : Fin 147)} {w : Out (132 : Fin 147)}
    (hS : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (132 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post132 W x w := by
  unfold Post132 ProofOnlyLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post132 {W : World} {F : In (132 : Fin 147) → Core pureSignature (Out (132 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post132 W x w) : ProofOnlyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (132 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ProofOnlyLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post132 W _ _ := h _ _ _ hF
  unfold Post132 ProofOnlyLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 133 (`fields_are_proofs`): `FieldsAreProofsSpec` at one call. -/
def Post133 (W : World) (x : In (133 : Fin 147)) (w : Out (133 : Fin 147)) : Prop :=
  FieldsAreProofsSpec W (fun a1 a2 => point x w (show In (133 : Fin 147) from (a1, a2)))

theorem post_of133 {W : World} {F : In (133 : Fin 147) → Core pureSignature (Out (133 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (133 : Fin 147)} {w : Out (133 : Fin 147)}
    (hS : FieldsAreProofsSpec W (fun a1 a2 => atCursor F q (show In (133 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post133 W x w := by
  unfold Post133 FieldsAreProofsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post133 {W : World} {F : In (133 : Fin 147) → Core pureSignature (Out (133 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post133 W x w) : FieldsAreProofsSpec W (fun a1 a2 => atCursor F q (show In (133 : Fin 147) from (a1, a2))) := by
  unfold FieldsAreProofsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post133 W _ _ := h _ _ _ hF
  unfold Post133 FieldsAreProofsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 134 (`fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once`): `FieldsAreProofsClosureSpec` at one call. -/
def Post134 (W : World) (x : In (134 : Fin 147)) (w : Out (134 : Fin 147)) : Prop :=
  FieldsAreProofsClosureSpec W (fun a1 a2 => point x w (show In (134 : Fin 147) from (a1, a2)))

theorem post_of134 {W : World} {F : In (134 : Fin 147) → Core pureSignature (Out (134 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (134 : Fin 147)} {w : Out (134 : Fin 147)}
    (hS : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor F q (show In (134 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post134 W x w := by
  unfold Post134 FieldsAreProofsClosureSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post134 {W : World} {F : In (134 : Fin 147) → Core pureSignature (Out (134 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post134 W x w) : FieldsAreProofsClosureSpec W (fun a1 a2 => atCursor F q (show In (134 : Fin 147) from (a1, a2))) := by
  unfold FieldsAreProofsClosureSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post134 W _ _ := h _ _ _ hF
  unfold Post134 FieldsAreProofsClosureSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 135 (`k_constructor`): `KConstructorSpec` at one call. -/
def Post135 (W : World) (x : In (135 : Fin 147)) (w : Out (135 : Fin 147)) : Prop :=
  KConstructorSpec W (fun a1 a2 a3 a4 => point x w (show In (135 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of135 {W : World} {F : In (135 : Fin 147) → Core pureSignature (Out (135 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (135 : Fin 147)} {w : Out (135 : Fin 147)}
    (hS : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (135 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post135 W x w := by
  unfold Post135 KConstructorSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post135 {W : World} {F : In (135 : Fin 147) → Core pureSignature (Out (135 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post135 W x w) : KConstructorSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (135 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold KConstructorSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post135 W _ _ := h _ _ _ hF
  unfold Post135 KConstructorSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 136 (`unfold`): `UnfoldSpec` at one call. -/
def Post136 (W : World) (x : In (136 : Fin 147)) (w : Out (136 : Fin 147)) : Prop :=
  UnfoldSpec W (fun a1 a2 a3 a4 a5 => point x w (show In (136 : Fin 147) from (a1, a2, a3, a4, a5)))

theorem post_of136 {W : World} {F : In (136 : Fin 147) → Core pureSignature (Out (136 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (136 : Fin 147)} {w : Out (136 : Fin 147)}
    (hS : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (136 : Fin 147) from (a1, a2, a3, a4, a5)))) (hF : F x q = ok (w, mid)) : Post136 W x w := by
  unfold Post136 UnfoldSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post136 {W : World} {F : In (136 : Fin 147) → Core pureSignature (Out (136 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post136 W x w) : UnfoldSpec W (fun a1 a2 a3 a4 a5 => atCursor F q (show In (136 : Fin 147) from (a1, a2, a3, a4, a5))) := by
  unfold UnfoldSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post136 W _ _ := h _ _ _ hF
  unfold Post136 UnfoldSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 137 (`unfold_body`): `UnfoldBodySpec` at one call. -/
def Post137 (W : World) (x : In (137 : Fin 147)) (w : Out (137 : Fin 147)) : Prop :=
  UnfoldBodySpec W (fun a1 a2 a3 a4 => point x w (show In (137 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of137 {W : World} {F : In (137 : Fin 147) → Core pureSignature (Out (137 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (137 : Fin 147)} {w : Out (137 : Fin 147)}
    (hS : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (137 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post137 W x w := by
  unfold Post137 UnfoldBodySpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post137 {W : World} {F : In (137 : Fin 147) → Core pureSignature (Out (137 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post137 W x w) : UnfoldBodySpec W (fun a1 a2 a3 a4 => atCursor F q (show In (137 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold UnfoldBodySpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post137 W _ _ := h _ _ _ hF
  unfold Post137 UnfoldBodySpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 138 (`apply_spine`): `ApplySpineSpec` at one call. -/
def Post138 (W : World) (x : In (138 : Fin 147)) (w : Out (138 : Fin 147)) : Prop :=
  ApplySpineSpec W (fun a1 a2 a3 => point x w (show In (138 : Fin 147) from (a1, a2, a3)))

theorem post_of138 {W : World} {F : In (138 : Fin 147) → Core pureSignature (Out (138 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (138 : Fin 147)} {w : Out (138 : Fin 147)}
    (hS : ApplySpineSpec W (fun a1 a2 a3 => atCursor F q (show In (138 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post138 W x w := by
  unfold Post138 ApplySpineSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post138 {W : World} {F : In (138 : Fin 147) → Core pureSignature (Out (138 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post138 W x w) : ApplySpineSpec W (fun a1 a2 a3 => atCursor F q (show In (138 : Fin 147) from (a1, a2, a3))) := by
  unfold ApplySpineSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post138 W _ _ := h _ _ _ hF
  unfold Post138 ApplySpineSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 139 (`definition`): `DefinitionSpec` at one call. -/
def Post139 (W : World) (x : In (139 : Fin 147)) (w : Out (139 : Fin 147)) : Prop :=
  DefinitionSpec W (fun a1 a2 a3 => point x w (show In (139 : Fin 147) from (a1, a2, a3)))

theorem post_of139 {W : World} {F : In (139 : Fin 147) → Core pureSignature (Out (139 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (139 : Fin 147)} {w : Out (139 : Fin 147)}
    (hS : DefinitionSpec W (fun a1 a2 a3 => atCursor F q (show In (139 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post139 W x w := by
  unfold Post139 DefinitionSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post139 {W : World} {F : In (139 : Fin 147) → Core pureSignature (Out (139 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post139 W x w) : DefinitionSpec W (fun a1 a2 a3 => atCursor F q (show In (139 : Fin 147) from (a1, a2, a3))) := by
  unfold DefinitionSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post139 W _ _ := h _ _ _ hF
  unfold Post139 DefinitionSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 140 (`native_arithmetic`): `NativeArithmeticSpec` at one call. -/
def Post140 (W : World) (x : In (140 : Fin 147)) (w : Out (140 : Fin 147)) : Prop :=
  NativeArithmeticSpec W (fun a1 a2 a3 a4 => point x w (show In (140 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of140 {W : World} {F : In (140 : Fin 147) → Core pureSignature (Out (140 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (140 : Fin 147)} {w : Out (140 : Fin 147)}
    (hS : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (140 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post140 W x w := by
  unfold Post140 NativeArithmeticSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post140 {W : World} {F : In (140 : Fin 147) → Core pureSignature (Out (140 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post140 W x w) : NativeArithmeticSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (140 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold NativeArithmeticSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post140 W _ _ := h _ _ _ hF
  unfold Post140 NativeArithmeticSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 141 (`native_operands`): `NativeOperandsSpec` at one call. -/
def Post141 (W : World) (x : In (141 : Fin 147)) (w : Out (141 : Fin 147)) : Prop :=
  NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (141 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of141 {W : World} {F : In (141 : Fin 147) → Core pureSignature (Out (141 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (141 : Fin 147)} {w : Out (141 : Fin 147)}
    (hS : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (141 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post141 W x w := by
  unfold Post141 NativeOperandsSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post141 {W : World} {F : In (141 : Fin 147) → Core pureSignature (Out (141 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post141 W x w) : NativeOperandsSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (141 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold NativeOperandsSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post141 W _ _ := h _ _ _ hF
  unfold Post141 NativeOperandsSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 142 (`increment_operand`): `IncrementOperandSpec` at one call. -/
def Post142 (W : World) (x : In (142 : Fin 147)) (w : Out (142 : Fin 147)) : Prop :=
  IncrementOperandSpec W (fun a1 a2 a3 a4 => point x w (show In (142 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of142 {W : World} {F : In (142 : Fin 147) → Core pureSignature (Out (142 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (142 : Fin 147)} {w : Out (142 : Fin 147)}
    (hS : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (142 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post142 W x w := by
  unfold Post142 IncrementOperandSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post142 {W : World} {F : In (142 : Fin 147) → Core pureSignature (Out (142 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post142 W x w) : IncrementOperandSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (142 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold IncrementOperandSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post142 W _ _ := h _ _ _ hF
  unfold Post142 IncrementOperandSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 143 (`increment_operand_loop`): `IncrementOperandLoopSpec` at one call. -/
def Post143 (W : World) (x : In (143 : Fin 147)) (w : Out (143 : Fin 147)) : Prop :=
  IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => point x w (show In (143 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)))

theorem post_of143 {W : World} {F : In (143 : Fin 147) → Core pureSignature (Out (143 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (143 : Fin 147)} {w : Out (143 : Fin 147)}
    (hS : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => atCursor F q (show In (143 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)))) (hF : F x q = ok (w, mid)) : Post143 W x w := by
  unfold Post143 IncrementOperandLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post143 {W : World} {F : In (143 : Fin 147) → Core pureSignature (Out (143 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post143 W x w) : IncrementOperandLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => atCursor F q (show In (143 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))) := by
  unfold IncrementOperandLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post143 W _ _ := h _ _ _ hF
  unfold Post143 IncrementOperandLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 144 (`nat_from_whnf`): `AsNatSpec` at one call. -/
def Post144 (W : World) (x : In (144 : Fin 147)) (w : Out (144 : Fin 147)) : Prop :=
  AsNatSpec W (fun a1 a2 => point x w (show In (144 : Fin 147) from (a1, a2)))

theorem post_of144 {W : World} {F : In (144 : Fin 147) → Core pureSignature (Out (144 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (144 : Fin 147)} {w : Out (144 : Fin 147)}
    (hS : AsNatSpec W (fun a1 a2 => atCursor F q (show In (144 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post144 W x w := by
  unfold Post144 AsNatSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post144 {W : World} {F : In (144 : Fin 147) → Core pureSignature (Out (144 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post144 W x w) : AsNatSpec W (fun a1 a2 => atCursor F q (show In (144 : Fin 147) from (a1, a2))) := by
  unfold AsNatSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post144 W _ _ := h _ _ _ hF
  unfold Post144 AsNatSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 145 (`nat_from_whnf_loop`): `NatFromWhnfLoopSpec` at one call. -/
def Post145 (W : World) (x : In (145 : Fin 147)) (w : Out (145 : Fin 147)) : Prop :=
  NatFromWhnfLoopSpec W (fun a1 a2 a3 => point x w (show In (145 : Fin 147) from (a1, a2, a3)))

theorem post_of145 {W : World} {F : In (145 : Fin 147) → Core pureSignature (Out (145 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (145 : Fin 147)} {w : Out (145 : Fin 147)}
    (hS : NatFromWhnfLoopSpec W (fun a1 a2 a3 => atCursor F q (show In (145 : Fin 147) from (a1, a2, a3)))) (hF : F x q = ok (w, mid)) : Post145 W x w := by
  unfold Post145 NatFromWhnfLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post145 {W : World} {F : In (145 : Fin 147) → Core pureSignature (Out (145 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post145 W x w) : NatFromWhnfLoopSpec W (fun a1 a2 a3 => atCursor F q (show In (145 : Fin 147) from (a1, a2, a3))) := by
  unfold NatFromWhnfLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post145 W _ _ := h _ _ _ hF
  unfold Post145 NatFromWhnfLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 146 (`as_nat`): `AsNatSpec` at one call. -/
def Post146 (W : World) (x : In (146 : Fin 147)) (w : Out (146 : Fin 147)) : Prop :=
  AsNatSpec W (fun a1 a2 => point x w (show In (146 : Fin 147) from (a1, a2)))

theorem post_of146 {W : World} {F : In (146 : Fin 147) → Core pureSignature (Out (146 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (146 : Fin 147)} {w : Out (146 : Fin 147)}
    (hS : AsNatSpec W (fun a1 a2 => atCursor F q (show In (146 : Fin 147) from (a1, a2)))) (hF : F x q = ok (w, mid)) : Post146 W x w := by
  unfold Post146 AsNatSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post146 {W : World} {F : In (146 : Fin 147) → Core pureSignature (Out (146 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post146 W x w) : AsNatSpec W (fun a1 a2 => atCursor F q (show In (146 : Fin 147) from (a1, a2))) := by
  unfold AsNatSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post146 W _ _ := h _ _ _ hF
  unfold Post146 AsNatSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 70 (`string_list_loop`): `StringListLoopSpec` at one call. -/
def Post70 (W : World) (x : In (70 : Fin 147)) (w : Out (70 : Fin 147)) : Prop :=
  StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => point x w (show In (70 : Fin 147) from (a1, a2, a3, a4, a5, a6)))

theorem post_of70 {W : World} {F : In (70 : Fin 147) → Core pureSignature (Out (70 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (70 : Fin 147)} {w : Out (70 : Fin 147)}
    (hS : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (70 : Fin 147) from (a1, a2, a3, a4, a5, a6)))) (hF : F x q = ok (w, mid)) : Post70 W x w := by
  unfold Post70 StringListLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post70 {W : World} {F : In (70 : Fin 147) → Core pureSignature (Out (70 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post70 W x w) : StringListLoopSpec W (fun a1 a2 a3 a4 a5 a6 => atCursor F q (show In (70 : Fin 147) from (a1, a2, a3, a4, a5, a6))) := by
  unfold StringListLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post70 W _ _ := h _ _ _ hF
  unfold Post70 StringListLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 84 (`conv_spines_loop`): `ConvSpinesLoopSpec` at one call. -/
def Post84 (W : World) (x : In (84 : Fin 147)) (w : Out (84 : Fin 147)) : Prop :=
  ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => point x w (show In (84 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))

theorem post_of84 {W : World} {F : In (84 : Fin 147) → Core pureSignature (Out (84 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (84 : Fin 147)} {w : Out (84 : Fin 147)}
    (hS : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In (84 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)))) (hF : F x q = ok (w, mid)) : Post84 W x w := by
  unfold Post84 ConvSpinesLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post84 {W : World} {F : In (84 : Fin 147) → Core pureSignature (Out (84 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post84 W x w) : ConvSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => atCursor F q (show In (84 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18))) := by
  unfold ConvSpinesLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post84 W _ _ := h _ _ _ hF
  unfold Post84 ConvSpinesLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 86 (`probe_spines_loop`): `ProbeSpinesLoopSpec` at one call. -/
def Post86 (W : World) (x : In (86 : Fin 147)) (w : Out (86 : Fin 147)) : Prop :=
  ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => point x w (show In (86 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19)))

theorem post_of86 {W : World} {F : In (86 : Fin 147) → Core pureSignature (Out (86 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (86 : Fin 147)} {w : Out (86 : Fin 147)}
    (hS : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor F q (show In (86 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19)))) (hF : F x q = ok (w, mid)) : Post86 W x w := by
  unfold Post86 ProbeSpinesLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post86 {W : World} {F : In (86 : Fin 147) → Core pureSignature (Out (86 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post86 W x w) : ProbeSpinesLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => atCursor F q (show In (86 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19))) := by
  unfold ProbeSpinesLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post86 W _ _ := h _ _ _ hF
  unfold Post86 ProbeSpinesLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 92 (`congruent_step_loop`): `CongruentStepLoopSpec` at one call. -/
def Post92 (W : World) (x : In (92 : Fin 147)) (w : Out (92 : Fin 147)) : Prop :=
  CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => point x w (show In (92 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))

theorem post_of92 {W : World} {F : In (92 : Fin 147) → Core pureSignature (Out (92 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (92 : Fin 147)} {w : Out (92 : Fin 147)}
    (hS : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In (92 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23)))) (hF : F x q = ok (w, mid)) : Post92 W x w := by
  unfold Post92 CongruentStepLoopSpec at *
  intros
  rename_i hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  apply hS <;> (try exact atCursor_of hF)
  all_goals assumption

theorem of_post92 {W : World} {F : In (92 : Fin 147) → Core pureSignature (Out (92 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post92 W x w) : CongruentStepLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => atCursor F q (show In (92 : Fin 147) from (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23))) := by
  unfold CongruentStepLoopSpec
  intros
  rename_i hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post92 W _ _ := h _ _ _ hF
  unfold Post92 CongruentStepLoopSpec at hP
  apply hP <;> (try exact point_self _ _)
  all_goals assumption

/-- Member 123 (`same_family_instance_loop`): `SameFamilyLoopSpec` at one call. -/
def Post123 (W : World) (x : In (123 : Fin 147)) (w : Out (123 : Fin 147)) : Prop :=
  SameFamilyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (123 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of123 {W : World} {F : In (123 : Fin 147) → Core pureSignature (Out (123 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (123 : Fin 147)} {w : Out (123 : Fin 147)}
    (hS : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (123 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post123 W x w := by
  unfold Post123 SameFamilyLoopSpec at *
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  exact @hS G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (atCursor_of hF)

theorem of_post123 {W : World} {F : In (123 : Fin 147) → Core pureSignature (Out (123 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post123 W x w) : SameFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (123 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold SameFamilyLoopSpec
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post123 W _ _ := h _ _ _ hF
  unfold Post123 SameFamilyLoopSpec at hP
  exact @hP G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (point_self _ _)
/-- Member 128 (`constructor_of_family_loop`): `ConstructorOfFamilyLoopSpec` at one call. -/
def Post128 (W : World) (x : In (128 : Fin 147)) (w : Out (128 : Fin 147)) : Prop :=
  ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => point x w (show In (128 : Fin 147) from (a1, a2, a3, a4)))

theorem post_of128 {W : World} {F : In (128 : Fin 147) → Core pureSignature (Out (128 : Fin 147))}
    {q mid : Cursor pureSignature} {x : In (128 : Fin 147)} {w : Out (128 : Fin 147)}
    (hS : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (128 : Fin 147) from (a1, a2, a3, a4)))) (hF : F x q = ok (w, mid)) : Post128 W x w := by
  unfold Post128 ConstructorOfFamilyLoopSpec at *
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hp
  obtain ⟨hx, hw⟩ := point_ok hp
  subst hx; subst hw
  exact @hS G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (atCursor_of hF)

theorem of_post128 {W : World} {F : In (128 : Fin 147) → Core pureSignature (Out (128 : Fin 147))}
    {q : Cursor pureSignature}
    (h : ∀ x w mid, F x q = ok (w, mid) → Post128 W x w) : ConstructorOfFamilyLoopSpec W (fun a1 a2 a3 a4 => atCursor F q (show In (128 : Fin 147) from (a1, a2, a3, a4))) := by
  unfold ConstructorOfFamilyLoopSpec
  intro G Δ iter en a e aV eV aA eA o out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hfn
  obtain ⟨mid, hF⟩ := of_atCursor hfn
  have hP : Post128 W _ _ := h _ _ _ hF
  unfold Post128 ConstructorOfFamilyLoopSpec at hP
  exact @hP G Δ iter en a e aV eV aA eA o _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (point_self _ _)
/-- The members' contracts, by index: each member's `Proof.Core` field read at one call. -/
def memberPost (W : World) : (i : Fin 147) → In i → Out i → Prop
  | ⟨0, _⟩ => Post0 W
  | ⟨1, _⟩ => Post1 W
  | ⟨2, _⟩ => Post2 W
  | ⟨3, _⟩ => Post3 W
  | ⟨4, _⟩ => Post4 W
  | ⟨5, _⟩ => Post5 W
  | ⟨6, _⟩ => Post6 W
  | ⟨7, _⟩ => Post7 W
  | ⟨8, _⟩ => Post8 W
  | ⟨9, _⟩ => Post9 W
  | ⟨10, _⟩ => Post10 W
  | ⟨11, _⟩ => Post11 W
  | ⟨12, _⟩ => Post12 W
  | ⟨13, _⟩ => Post13 W
  | ⟨14, _⟩ => Post14 W
  | ⟨15, _⟩ => Post15 W
  | ⟨16, _⟩ => Post16 W
  | ⟨17, _⟩ => Post17 W
  | ⟨18, _⟩ => Post18 W
  | ⟨19, _⟩ => Post19 W
  | ⟨20, _⟩ => Post20 W
  | ⟨21, _⟩ => Post21 W
  | ⟨22, _⟩ => Post22 W
  | ⟨23, _⟩ => Post23 W
  | ⟨24, _⟩ => Post24 W
  | ⟨25, _⟩ => Post25 W
  | ⟨26, _⟩ => Post26 W
  | ⟨27, _⟩ => Post27 W
  | ⟨28, _⟩ => Post28 W
  | ⟨29, _⟩ => Post29 W
  | ⟨30, _⟩ => Post30 W
  | ⟨31, _⟩ => Post31 W
  | ⟨32, _⟩ => Post32 W
  | ⟨33, _⟩ => Post33 W
  | ⟨34, _⟩ => Post34 W
  | ⟨35, _⟩ => Post35 W
  | ⟨36, _⟩ => Post36 W
  | ⟨37, _⟩ => Post37 W
  | ⟨38, _⟩ => Post38 W
  | ⟨39, _⟩ => Post39 W
  | ⟨40, _⟩ => Post40 W
  | ⟨41, _⟩ => Post41 W
  | ⟨42, _⟩ => Post42 W
  | ⟨43, _⟩ => Post43 W
  | ⟨44, _⟩ => Post44 W
  | ⟨45, _⟩ => Post45 W
  | ⟨46, _⟩ => Post46 W
  | ⟨47, _⟩ => Post47 W
  | ⟨48, _⟩ => Post48 W
  | ⟨49, _⟩ => Post49 W
  | ⟨50, _⟩ => Post50 W
  | ⟨51, _⟩ => Post51 W
  | ⟨52, _⟩ => Post52 W
  | ⟨53, _⟩ => Post53 W
  | ⟨54, _⟩ => Post54 W
  | ⟨55, _⟩ => Post55 W
  | ⟨56, _⟩ => Post56 W
  | ⟨57, _⟩ => Post57 W
  | ⟨58, _⟩ => Post58 W
  | ⟨59, _⟩ => Post59 W
  | ⟨60, _⟩ => Post60 W
  | ⟨61, _⟩ => Post61 W
  | ⟨62, _⟩ => Post62 W
  | ⟨63, _⟩ => Post63 W
  | ⟨64, _⟩ => Post64 W
  | ⟨65, _⟩ => Post65 W
  | ⟨66, _⟩ => Post66 W
  | ⟨67, _⟩ => Post67 W
  | ⟨68, _⟩ => Post68 W
  | ⟨69, _⟩ => Post69 W
  | ⟨70, _⟩ => Post70 W
  | ⟨71, _⟩ => Post71 W
  | ⟨72, _⟩ => Post72 W
  | ⟨73, _⟩ => Post73 W
  | ⟨74, _⟩ => Post74 W
  | ⟨75, _⟩ => Post75 W
  | ⟨76, _⟩ => Post76 W
  | ⟨77, _⟩ => Post77 W
  | ⟨78, _⟩ => Post78 W
  | ⟨79, _⟩ => Post79 W
  | ⟨80, _⟩ => Post80 W
  | ⟨81, _⟩ => Post81 W
  | ⟨82, _⟩ => Post82 W
  | ⟨83, _⟩ => Post83 W
  | ⟨84, _⟩ => Post84 W
  | ⟨85, _⟩ => Post85 W
  | ⟨86, _⟩ => Post86 W
  | ⟨87, _⟩ => Post87 W
  | ⟨88, _⟩ => Post88 W
  | ⟨89, _⟩ => Post89 W
  | ⟨90, _⟩ => Post90 W
  | ⟨91, _⟩ => Post91 W
  | ⟨92, _⟩ => Post92 W
  | ⟨93, _⟩ => Post93 W
  | ⟨94, _⟩ => Post94 W
  | ⟨95, _⟩ => Post95 W
  | ⟨96, _⟩ => Post96 W
  | ⟨97, _⟩ => Post97 W
  | ⟨98, _⟩ => Post98 W
  | ⟨99, _⟩ => Post99 W
  | ⟨100, _⟩ => Post100 W
  | ⟨101, _⟩ => Post101 W
  | ⟨102, _⟩ => Post102 W
  | ⟨103, _⟩ => Post103 W
  | ⟨104, _⟩ => Post104 W
  | ⟨105, _⟩ => Post105 W
  | ⟨106, _⟩ => Post106 W
  | ⟨107, _⟩ => Post107 W
  | ⟨108, _⟩ => Post108 W
  | ⟨109, _⟩ => Post109 W
  | ⟨110, _⟩ => Post110 W
  | ⟨111, _⟩ => Post111 W
  | ⟨112, _⟩ => Post112 W
  | ⟨113, _⟩ => Post113 W
  | ⟨114, _⟩ => Post114 W
  | ⟨115, _⟩ => Post115 W
  | ⟨116, _⟩ => Post116 W
  | ⟨117, _⟩ => Post117 W
  | ⟨118, _⟩ => Post118 W
  | ⟨119, _⟩ => Post119 W
  | ⟨120, _⟩ => Post120 W
  | ⟨121, _⟩ => Post121 W
  | ⟨122, _⟩ => Post122 W
  | ⟨123, _⟩ => Post123 W
  | ⟨124, _⟩ => Post124 W
  | ⟨125, _⟩ => Post125 W
  | ⟨126, _⟩ => Post126 W
  | ⟨127, _⟩ => Post127 W
  | ⟨128, _⟩ => Post128 W
  | ⟨129, _⟩ => Post129 W
  | ⟨130, _⟩ => Post130 W
  | ⟨131, _⟩ => Post131 W
  | ⟨132, _⟩ => Post132 W
  | ⟨133, _⟩ => Post133 W
  | ⟨134, _⟩ => Post134 W
  | ⟨135, _⟩ => Post135 W
  | ⟨136, _⟩ => Post136 W
  | ⟨137, _⟩ => Post137 W
  | ⟨138, _⟩ => Post138 W
  | ⟨139, _⟩ => Post139 W
  | ⟨140, _⟩ => Post140 W
  | ⟨141, _⟩ => Post141 W
  | ⟨142, _⟩ => Post142 W
  | ⟨143, _⟩ => Post143 W
  | ⟨144, _⟩ => Post144 W
  | ⟨145, _⟩ => Post145 W
  | ⟨146, _⟩ => Post146 W
  | ⟨n + 147, h⟩ => absurd h (by omega)

/-- A member's run specification: it consumes a prefix, and on a legal cursor its value satisfies the member's
contract. -/
def memberSpec (W : World) (c : PureClosures)
    (o : Option InputId) (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i)
    (mid : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ mid) ∧ (AllReplies (LegalReply c o) q → memberPost W i x w)

/-- The knot: from the members' step obligations, every member's run satisfies its specification. -/
theorem evaluator_knot {W : World} {c : PureClosures}
    {o : Option InputId}
    (hstep : ∀ i x, MBodySpec (memberSpec W c o) (memberSpec W c o i x) (members i x))
    (i : Fin 147) (x : In i) :
    CoreSpec (memberSpec W c o i x) ((Body.mutual members i x).eval (Body.mutual members i x).entry) :=
  Body.mutual_spec members hstep i x

end Layered.Nbe.Physical.Knot
