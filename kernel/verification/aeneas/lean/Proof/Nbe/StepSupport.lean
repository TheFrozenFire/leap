import Proof.Nbe.DeltaActions
import Proof.Nbe.TelescopeSignature

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A shape comparison finishes conversion with its Boolean verdict. -/
noncomputable def stopBoolAction (f : nbe.Engine → nbe.V → nbe.V →
    Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : ConvAction := fun self x y => do
  let out ← coldBool f self x y
  ok (.inr out)

theorem stopBoolAction_post {W names G Δ self x y a b key o f out}
    (h : stopBoolAction f self x y = ok out)
    (hcall : ∀ result, f self x y = ok result →
      EnginePost W names G Δ self result (fun Δ' G' _ r =>
        r = true → AtOrigin G' o Δ' fun Δ'' => ConvD W Δ'' a b)) :
    EnginePost W names G Δ self (actionOut out) (ConvStepOut W key o a b) := by
  unfold stopBoolAction at h
  obtain ⟨result, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  apply coldBool_post hc
  intro result call
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hcall result call
  exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun r hr ht => (hq1 r hr ht).mono fun _ hd => .inl hd⟩

/-- Π-shaped values are compared before constructor and neutral tests. -/
noncomputable def piAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let view ← nbe.Engine.view self
  let px ← nbe.View.is_pi view x
  if px then
    let py ← nbe.View.is_pi view y
    if py then stopBoolAction (Proof.Core.conv_pis fs) self x y else passAction self x y
  else passAction self x y

theorem piAction_spec {W names fs} (ih : CoreSpec W names fs) : ActionContract W names (piAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold piAction at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨px, hpx, hc⟩ := bind_eq_ok hc
  cases px with
  | false => exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
  | true =>
    obtain ⟨py, hpy, hc⟩ := bind_eq_ok hc
    cases py with
    | false => exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
    | true =>
      apply stopBoolAction_post hc
      intro result hcall
      exact ih.conv_pis self x y result hcall G Δ a b hi hx hy hba hbb hux huy
        (isPi_of_test hx hpx) (isPi_of_test hy hpy)

/-- Two recognized predecessors continue conversion at their predecessor pair. -/
noncomputable def predecessorAction : ConvAction := fun self x y => do
  let (px, en1) ← nbe.Engine.nat_predecessor self x
  let (py, en2) ← nbe.Engine.nat_predecessor en1 y
  match px, py with
  | some vx, some vy => ok (.inr (.Ok (.Next vx vy), en2))
  | _, _ => ok (.inl en2)

theorem predecessorAction_spec {W names} (hPred : NeedsBC.NatPredecessorSpec W names) :
    ActionContract W names predecessorAction := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold predecessorAction at hc
  obtain ⟨⟨px, en1⟩, hcx, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hPred self x px en1 hcx G Δ a hi hx hba hux
  obtain ⟨⟨py, en2⟩, hcy, hc⟩ := bind_eq_ok hc
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hPred en1 y py en2 hcy G1 Δ1 b hi1 (hy.mono hs1)
    (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hy huy)
  have finishFalse : out = .inl en2 → EnginePost W names G Δ self (actionOut out)
      (ConvStepOut W (fun k => a.Below k ∧ b.Below k) (G.pairOrigin x y) a b) := by
    intro hout
    subst out
    exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2,
      fun _ hr => by cases hr; intro ht; cases ht⟩
  cases px with
  | none =>
    cases Result.ok_injective hc
    exact finishFalse rfl
  | some vx =>
    cases py with
    | none =>
      cases Result.ok_injective hc
      exact finishFalse rfl
    | some vy =>
      cases Result.ok_injective hc
      obtain ⟨a', hvx, hscx, hux', hpredx⟩ := hq1 _ rfl vx rfl
      obtain ⟨b', hvy, hscy, huy', hpredy⟩ := hq2 _ rfl vy rfl
      have hpx : natPred W a = some a' := hpredx Δ1 hi1.current (hf1.allows hux) rfl rfl
      have hpy : natPred W b = some b' := hpredy Δ2 hi2.current
        (hf2.allows (hg1.usableVal hf1 hy huy)) rfl rfl
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ hr => ?_⟩
      cases hr
      refine ⟨a', b', hvx.mono hs2.toStoreExtends, hvy, fun k hk => hscx k hk.1, fun k hk => hscy k hk.2, ?_, ?_,
        fun _ _ _ _ _ hc => hc.imp (Derives.convNatSucc hpx hpy) (Derives.convNatSucc hpy hpx)⟩
      · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hvx)
        rw [hg2.vals _ _ hslot]
        exact hux'.trans (LocalOrigin.Refines.join_left _ _)
      · obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
        rw [hg1.vals _ _ hslot] at huy'
        exact huy'.trans (LocalOrigin.Refines.join_right hux huy)

/-- Recognized zero values finish conversion immediately. -/
noncomputable def zeroAction : ConvAction := fun self x y => do
  let view ← nbe.Engine.view self
  let zx ← nbe.View.nat_zero view x
  if zx then
    let zy ← nbe.View.nat_zero view y
    if zy then ok (.inr (.Ok (.Done true), self)) else passAction self x y
  else passAction self x y

theorem zeroAction_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    ActionContract W names zeroAction := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold zeroAction at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  obtain ⟨zx, hzx, hc⟩ := bind_eq_ok hc
  cases zx with
  | false => exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
  | true =>
    obtain ⟨zy, hzy, hc⟩ := bind_eq_ok hc
    cases zy with
    | false => exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
    | true =>
      cases Result.ok_injective hc
      refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, ?_⟩
      intro result hr
      cases hr
      exact fun _ _ _ _ _ _ =>
        .inl (.convNatZero (NeedsBC.natZero_spec W names self view x a hv hx G Δ hi hzx) (NeedsBC.natZero_spec W names self view y b hv hy G Δ hi hzy))

end Kernel.Proof.Nbe
