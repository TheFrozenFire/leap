import Proof.Nbe.ConvActionFootprint
import Proof.Nbe.IotaChoiceFootprint
import Proof.Nbe.NatConstructorBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Swapping a binary test preserves the common-prefix state guarantee. -/
theorem Scalar2FootprintContract.swap {W names} {α : Type}
    {f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result α nbe.Failure × nbe.Engine)}
    (safe : Scalar2FootprintContract W names f) :
    Scalar2FootprintContract W names (fun self x y => f self y x) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  exact safe self y x out call G Δ b a inv hy hx bb ba uy ux n prefixes withinB withinA

/-- A constructor expansion bounds the new continuation value by an empty local prefix. -/
theorem coldNatL_footprint (W names) : ConvStepFootprintContract W names coldNatL := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldNatL at call
  obtain ⟨⟨r, en⟩, expanded, call⟩ := bind_eq_ok call
  have foot := nat_constructor_local_footprint expanded n
  obtain ⟨G1, Δ1, _, frame1, inv1, growth1, result1⟩ :=
    NeedsBC.natConstructor_spec W names self x _ expanded G Δ a inv hx ba ux
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot, inv1.prefixes, fun _ _ h => by cases h⟩
  | Ok c =>
    obtain ⟨C, hC, _, _, ctor⟩ := result1 c rfl
    have withinC : C.LocalPrefix W n := by
      have hc := ctor.here inv1.current (frame1.usable ux)
      cases a <;> try contradiction
      exact hc.localPrefix n
    cases Result.ok_injective call
    exact ⟨foot, inv1.prefixes, fun u v h => by
      cases h; exact ⟨⟨C, hC, withinC⟩, ⟨b, hy.mono growth1, withinB⟩⟩⟩

/-- Right-oriented numeral expansion retains the left operand's prefix. -/
theorem coldNatR_footprint (W names) : ConvStepFootprintContract W names coldNatR := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldNatR at call
  obtain ⟨⟨r, en⟩, expanded, call⟩ := bind_eq_ok call
  have foot := nat_constructor_local_footprint expanded n
  obtain ⟨G1, Δ1, _, frame1, inv1, growth1, result1⟩ :=
    NeedsBC.natConstructor_spec W names self y _ expanded G Δ b inv hy bb uy
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot, inv1.prefixes, fun _ _ h => by cases h⟩
  | Ok c =>
    obtain ⟨C, hC, _, _, ctor⟩ := result1 c rfl
    have withinC : C.LocalPrefix W n := by
      have hc := ctor.here inv1.current (frame1.usable uy)
      cases b <;> try contradiction
      exact hc.localPrefix n
    cases Result.ok_injective call
    exact ⟨foot, inv1.prefixes, fun u v h => by
      cases h; exact ⟨⟨a, hx.mono growth1, withinA⟩, ⟨C, hC, withinC⟩⟩⟩

/-- String expansion and its weak-head reduction preserve the common operand prefix. -/
theorem coldStrL_footprint {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs)) :
    ConvStepFootprintContract W names (coldStrL fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldStrL at call
  obtain ⟨⟨r, en1⟩, expanded, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := ih.string_constructor_footprint self x _ expanded G Δ a inv hx ba ux
    n prefixes withinA
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.string_constructor self x _ expanded G Δ a inv hx ba ux
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ _ h => by cases h⟩
  | Ok c =>
    obtain ⟨C, hC, belowC, useC, _⟩ := result1 c rfl
    obtain ⟨C', hC', withinC⟩ := bounded1 c rfl
    cases Reads.functional hC' hC
    obtain ⟨⟨r2, en2⟩, reduced, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en1 c _ reduced G1 Δ1 C inv1 hC
      (frame1.depth ▸ belowC _ ba) (useC _ (frame1.usable ux)) n prefixes1 withinC
    obtain ⟨_, _, _, _, _, growth2, _⟩ := ih.whnf en1 c _ reduced G1 Δ1 C inv1 hC
      (frame1.depth ▸ belowC _ ba) (useC _ (frame1.usable ux))
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩
    | Ok d =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2, fun u v h => by
        cases h; exact ⟨bounded2 d rfl, ⟨b, hy.mono (growth1.trans growth2), withinB⟩⟩⟩

/-- Right-oriented string expansion retains the left operand's prefix. -/
theorem coldStrR_footprint {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs)) :
    ConvStepFootprintContract W names (coldStrR fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldStrR at call
  obtain ⟨⟨r, en1⟩, expanded, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := ih.string_constructor_footprint self y _ expanded G Δ b inv hy bb uy
    n prefixes withinB
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.string_constructor self y _ expanded G Δ b inv hy bb uy
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ _ h => by cases h⟩
  | Ok c =>
    obtain ⟨C, hC, belowC, useC, _⟩ := result1 c rfl
    obtain ⟨C', hC', withinC⟩ := bounded1 c rfl
    cases Reads.functional hC' hC
    obtain ⟨⟨r2, en2⟩, reduced, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en1 c _ reduced G1 Δ1 C inv1 hC
      (frame1.depth ▸ belowC _ bb) (useC _ (frame1.usable uy)) n prefixes1 withinC
    obtain ⟨_, _, _, _, _, growth2, _⟩ := ih.whnf en1 c _ reduced G1 Δ1 C inv1 hC
      (frame1.depth ▸ belowC _ bb) (useC _ (frame1.usable uy))
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩
    | Ok d =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2, fun u v h => by
        cases h; exact ⟨⟨a, hx.mono (growth1.trans growth2), withinA⟩, bounded2 d rfl⟩⟩

/-- The final cold tests compose both structure-eta orientations with unit comparison. -/
theorem coldFallback_footprint {W names fs} (ih : CoreSpec W names fs)
    (eta : Scalar2FootprintContract W names (Proof.Core.conv_structure_eta fs))
    (unit : Scalar2FootprintContract W names (Proof.Core.conv_unit fs)) :
    ConvStepFootprintContract W names (coldFallback fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldFallback at call
  obtain ⟨⟨r1, en1⟩, first, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1⟩ := eta self x y _ first G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.conv_structure_eta self x y _ first G Δ a b inv hx hy ba bb ux uy
  cases r1 with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ _ h => by cases h⟩
  | Ok equal =>
    cases equal with
    | true => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ _ h => by cases h⟩
    | false =>
      obtain ⟨⟨r2, en2⟩, second, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := eta en1 y x _ second G1 Δ1 b a inv1 (hy.mono growth1) (hx.mono growth1)
        (frame1.depth ▸ bb) (frame1.depth ▸ ba) (ghost1.usableVal frame1 hy uy) (ghost1.usableVal frame1 hx ux)
        n prefixes1 withinB withinA
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := ih.conv_structure_eta en1 y x _ second G1 Δ1 b a inv1
        (hy.mono growth1) (hx.mono growth1) (frame1.depth ▸ bb) (frame1.depth ▸ ba)
        (ghost1.usableVal frame1 hy uy) (ghost1.usableVal frame1 hx ux)
      cases r2 with
      | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩
      | Ok equal =>
        cases equal with
        | true => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩
        | false =>
          have tail := coldBool_footprint unit en2 x y out call G2 Δ2 a b inv2
            (hx.mono (growth1.trans growth2)) (hy.mono (growth1.trans growth2))
            ((frame1.trans frame2).depth ▸ ba) ((frame1.trans frame2).depth ▸ bb)
            ((ghost1.trans ghost2 growth1).usableVal (frame1.trans frame2) hx ux)
            ((ghost1.trans ghost2 growth1).usableVal (frame1.trans frame2) hy uy)
            n prefixes2 withinA withinB
          exact ⟨(foot1.trans foot2).trans tail.1, tail.2⟩

/-- Cold runtime dispatch preserves the operand prefix through literal expansion and binder comparisons. -/
theorem coldRuntime_footprint {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (lambdas : Scalar2FootprintContract W names (Proof.Core.conv_lambdas fs))
    (eta : Scalar2FootprintContract W names (Proof.Core.conv_eta fs))
    (structureEta : Scalar2FootprintContract W names (Proof.Core.conv_structure_eta fs))
    (unit : Scalar2FootprintContract W names (Proof.Core.conv_unit fs)) :
    ConvStepFootprintContract W names (coldRuntime fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldRuntime at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨vx, _, call⟩ := bind_eq_ok call
  obtain ⟨vy, _, call⟩ := bind_eq_ok call
  cases vx <;> cases vy
  all_goals dsimp only at call
  all_goals first
    | exact coldBool_footprint lambdas self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldBool_footprint eta self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldBool_footprint eta self y x out call G Δ b a inv hy hx bb ba uy ux n prefixes withinB withinA
    | exact coldNatL_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldNatR_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldStrL_footprint ih whnf self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldStrR_footprint ih whnf self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact coldFallback_footprint ih structureEta unit self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- Proof irrelevance and cold runtime dispatch establish the generated cold body's footprint. -/
theorem conv_cold_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (lambdas : Scalar2FootprintContract W names (Proof.Core.conv_lambdas fs))
    (eta : Scalar2FootprintContract W names (Proof.Core.conv_eta fs))
    (structureEta : Scalar2FootprintContract W names (Proof.Core.conv_structure_eta fs))
    (unit : Scalar2FootprintContract W names (Proof.Core.conv_unit fs))
    (proof : Scalar2FootprintContract W names (Proof.Core.proof_irrelevant fs)) :
    ConvStepFootprintContract W names (Proof.Core.conv_cold (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  rw [conv_cold_body_eq] at call
  unfold coldEntry at call
  obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1⟩ := proof self x y _ compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.proof_irrelevant self x y _ compared G Δ a b inv hx hy ba bb ux uy
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
  | Ok verdict =>
    cases verdict with
    | some equal => cases Result.ok_injective call; exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
    | none =>
      obtain ⟨foot2, prefixes2, bounded2⟩ := coldRuntime_footprint ih whnf lambdas eta structureEta unit en x y out call
        G1 Δ1 a b inv1 (hx.mono growth1) (hy.mono growth1) (frame1.depth ▸ ba) (frame1.depth ▸ bb)
        (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy) n prefixes1 withinA withinB
      exact ⟨foot.trans foot2, prefixes2, bounded2⟩

end Kernel.Proof.Nbe
