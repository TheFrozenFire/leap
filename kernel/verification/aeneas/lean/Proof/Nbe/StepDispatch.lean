import Proof.Nbe.StepShapes

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A matching neutral head enables the positive spine-conversion probe. -/
noncomputable def headSpineAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let (same, en) ← nbe.Engine.same_head self x y
  spineAction fs same false en x y

theorem headSpineAction_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) :
    ActionContract W names (headSpineAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold headSpineAction at hc
  obtain ⟨⟨same, en⟩, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hSame self x y same en hcall G Δ a b hi hx hy hux huy
  exact convStep_prepend hx hy hg1 hf1 hs1
    (spineAction_spec ih same false en x y out hc G1 Δ1 a b hi1 (hx.mono hs1) (hy.mono hs1)
      (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
      (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy) (hq1 same rfl))

/-- Both neutral shapes permit a direct spine test before unfolding. -/
def neutralPairTest (self : nbe.Engine) (x y : nbe.V) : Result Bool := do
  let view ← nbe.Engine.view self
  let vx ← nbe.View.val view x
  match vx with
  | .Neutral .. =>
    let vy ← nbe.View.val view y
    match vy with
    | .Neutral .. => ok true
    | _ => ok false
  | _ => ok false

noncomputable def neutralFastAction (fs : Proof.Core.Functions) : ConvAction :=
  testAction neutralPairTest (fun self x y => do
    let view ← nbe.Engine.view self
    let reducible ← nbe.View.reducible view x
    if reducible then passAction self x y else headSpineAction fs self x y)

theorem neutralFastAction_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) :
    ActionContract W names (neutralFastAction fs) := by
  unfold neutralFastAction
  apply testAction_spec
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  obtain ⟨view, _, hc⟩ := bind_eq_ok hc
  obtain ⟨reducible, _, hc⟩ := bind_eq_ok hc
  cases reducible
  · exact headSpineAction_spec ih hSame self x y out hc G Δ a b hi hx hy hba hbb hux huy
  · exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy

/-- Remaining reducible values enter delta conversion; other shapes enter cold conversion. -/
noncomputable def chooseDeltaCold (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) := do
  let view ← nbe.Engine.view self
  let dx ← nbe.View.reducible view x
  if dx then Proof.Core.conv_delta fs self x y
  else
    let dy ← nbe.View.reducible view y
    if dy then Proof.Core.conv_delta fs self x y
    else Proof.Core.conv_cold fs self x y

theorem chooseDeltaCold_spec {W names fs} (ih : CoreSpec W names fs) :
    ConvStepContract W names (chooseDeltaCold fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold chooseDeltaCold at hc
  obtain ⟨view, _, hc⟩ := bind_eq_ok hc
  obtain ⟨dx, _, hc⟩ := bind_eq_ok hc
  cases dx with
  | true => exact ih.conv_delta self x y out hc G Δ a b hi hx hy hba hbb hux huy
  | false =>
    obtain ⟨dy, _, hc⟩ := bind_eq_ok hc
    cases dy
    · exact ih.conv_cold self x y out hc G Δ a b hi hx hy hba hbb hux huy
    · exact ih.conv_delta self x y out hc G Δ a b hi hx hy hba hbb hux huy

/-- The step dispatcher handles shapes, predecessors, zeros and direct neutrals before general conversion. -/
noncomputable def stepEntry (fs : Proof.Core.Functions) :=
  afterAction (shapeAction fs)
    (afterAction (piAction fs)
      (afterAction predecessorAction
        (afterAction zeroAction
          (afterAction (neutralFastAction fs) (chooseDeltaCold fs)))))

theorem stepEntry_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names)
    (hPred : NeedsBC.NatPredecessorSpec W names) (hZero : NeedsBC.NatZeroSpec W names) :
    ConvStepContract W names (stepEntry fs) :=
  afterAction_spec (shapeAction_spec ih)
    (afterAction_spec (piAction_spec ih)
      (afterAction_spec (predecessorAction_spec hPred)
        (afterAction_spec (zeroAction_spec hZero)
          (afterAction_spec (neutralFastAction_spec ih hSame) (chooseDeltaCold_spec ih)))))

private theorem bind_cont_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (fun k => Aeneas.Std.bind x k) (funext h)

/-- The step phases are the generated conversion-step body. -/
theorem conv_step_body_eq (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Proof.Core.conv_step (Proof.Core.body fs) self x y = stepEntry fs self x y := by
  dsimp only [Proof.Core.conv_step, Proof.Core.body]
  delta stepEntry afterAction shapeAction piAction predecessorAction zeroAction
    neutralFastAction neutralPairTest testAction headSpineAction spineAction boolAction
    chooseDeltaCold passAction stopBoolAction coldBool compareNats compareStrings
  dsimp only [Proof.Core.conv_lambdas, Proof.Core.conv_pis, Proof.Core.conv_delta,
    Proof.Core.conv_cold, Proof.Core.conv_spines]
  abstract_dispatch_callbacks [Proof.Core.conv_lambdas fs, Proof.Core.conv_pis fs,
    Proof.Core.conv_delta fs, Proof.Core.conv_cold fs, Proof.Core.conv_spines fs,
    nbe.Engine.same_head, nbe.Engine.nat_predecessor, nbe.Engine.level_eq,
    nbe.View.val, nbe.View.is_pi, nbe.View.nat_zero, nbe.View.reducible]
  dsimp only [Bind.bind, instMonadResult, Aeneas.Std.uncurry]
  simp only [nbe.Engine.view, bind_ok, Aeneas.Std.bind_assoc]
  apply bind_cont_congr
  intro vx
  apply bind_cont_congr
  intro vy
  cases vx <;> cases vy
  all_goals repeat' (subst_vars; first
    | with_reducible rfl
    | contradiction
    | dispatch_head_step
    | with_reducible dispatch_bind_congr
    | simp only [core.result.Result.map,
        nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once]
    | split)

/-- Every successful conversion step supplies its final verdict or certified successor pair. -/
theorem conv_step_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names)
    (hPred : NeedsBC.NatPredecessorSpec W names) (hZero : NeedsBC.NatZeroSpec W names) :
    Contract.conv_step W names (Proof.Core.body fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  rw [conv_step_body_eq] at hc
  exact stepEntry_spec ih hSame hPred hZero self x y out hc G Δ a b hi hx hy hba hbb hux huy

end Kernel.Proof.Nbe
