import Proof.Nbe.ReductionChoice
import Proof.Nbe.ProbeDispatch

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Two actions run in order until one decides the comparison. -/
noncomputable def andAction (first next : ConvAction) : ConvAction := fun self x y => do
  let result ← first self x y
  match result with
  | .inl en => next en x y
  | .inr out => ok (.inr out)

theorem andAction_for_spec {W names P first next}
    (hfirst : ActionFor W names P first) (hnext : ActionFor W names P next) :
    ActionFor W names P (andAction first next) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy hP
  unfold andAction at hc
  obtain ⟨result, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hfirst self x y result hcall G Δ a b hi hx hy hba hbb hux huy hP
  cases result with
  | inr result =>
    cases Result.ok_injective hc
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩
  | inl en =>
    exact convStep_prepend hx hy hg1 hf1 hs1
      (hnext en x y out hc G1 Δ1 a b hi1 (hx.mono hs1.toStoreExtends) (hy.mono hs1.toStoreExtends)
        (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
        (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy) hP)

theorem andAction_spec {W names first next}
    (hfirst : ActionContract W names first) (hnext : ActionContract W names next) :
    ActionContract W names (andAction first next) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  exact andAction_for_spec (P := fun _ _ => True) (.of_contract hfirst) (.of_contract hnext)
    self x y out hc G Δ a b hi hx hy hba hbb hux huy trivial

theorem testAction_for_spec {W names P test f} (hf : ActionFor W names P f) :
    ActionFor W names P (testAction test f) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy hP
  unfold testAction at hc
  obtain ⟨yes, _, hc⟩ := bind_eq_ok hc
  cases yes
  · exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
  · exact hf self x y out hc G Δ a b hi hx hy hba hbb hux huy hP

/-- Congruence drops its returned budget when used as a conversion probe. -/
noncomputable def congruentBool (fs : Proof.Core.Functions) (budget : U32)
    (self : nbe.Engine) (x y : nbe.V) := do
  let (r, en, _) ← Proof.Core.congruent fs self x y budget
  ok (r, en)

theorem congruentBool_spec {W names fs} (ih : CoreSpec W names fs) (budget : U32) :
    ConvContract W names (congruentBool fs budget) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold congruentBool at hc
  obtain ⟨⟨r, en, budget'⟩, hcall, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.congruent self x y budget _ hcall G Δ a b hi hx hy hba hbb hux huy
  exact ⟨G1, Δ1, hg1, hf1, hi1, hs1,
    fun b hb ht Δ' hc ho hp hs => (hq1 b hb ht Δ' hc ho hp hs).imp Derives.convCong Derives.convCong⟩

/-- The head test's persistent certificate for two input codes. -/
def MatchingHeads (a b : CVal) : Prop :=
  ∃ hx ex hy ey, a = .neutral hx ex ∧ b = .neutral hy ey ∧ SameHead hx hy

/-- A saved head verdict guards a normal or budgeted spine comparison. -/
noncomputable def spineAction (fs : Proof.Core.Functions) (same probe : Bool) : ConvAction :=
  if same then boolAction (if probe then Proof.Core.probe_spines fs else Proof.Core.conv_spines fs)
  else passAction

theorem spineAction_spec {W names fs} (ih : CoreSpec W names fs) (same probe : Bool) :
    ActionFor W names (fun a b => same = true → MatchingHeads a b) (spineAction fs same probe) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy hP
  unfold spineAction at hc
  cases same with
  | false => exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
  | true =>
    obtain ⟨ch, ex, ch', ey, rfl, rfl, hheads⟩ := hP rfl
    unfold boolAction at hc
    obtain ⟨⟨r, en⟩, hcall, hc⟩ := bind_eq_ok hc
    have hspec : SpineContract W names
        (if probe then Proof.Core.probe_spines fs else Proof.Core.conv_spines fs) := by
      cases probe
      · exact ih.conv_spines
      · exact ih.probe_spines
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
      hspec self x y _ hcall G Δ ch ex ch' ey hi hx hy hba hbb hux huy hheads
    cases r with
    | Err err =>
      cases Result.ok_injective hc
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok verdict =>
      cases verdict <;> cases Result.ok_injective hc
      · exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; intro ht; cases ht⟩
      · exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr; exact hq1 true rfl⟩

/-- Read-only reduction heuristics select one value of the original pair. -/
noncomputable def valueTest (test : nbe.View → nbe.V → Result Bool) (left : Bool)
    (self : nbe.Engine) (x y : nbe.V) := do
  let view ← nbe.Engine.view self
  test view (if left then x else y)

end Kernel.Proof.Nbe
