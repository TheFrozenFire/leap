import Proof.Nbe.ScalarBinderFootprint
import Proof.Nbe.TypeLevelFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The proposition binder callback instantiates and tests within its operands' common prefix. -/
theorem is_prop_type_binder_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (prop : ScalarFootprintContract W names (Proof.Core.is_prop_type fs)) :
    Scalar2FootprintContract W names (fun self p x =>
      Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  dsimp only [Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, bounded⟩ := instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | Ok b =>
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, useB, _⟩ := result1 b rfl
    obtain ⟨B', hB', withinB⟩ := bounded b rfl
    cases Reads.functional hB' hB
    obtain ⟨foot2, prefixes2⟩ := prop en b out call G1 Δ1 B inv1 hB
      (scopeB _ ⟨frame1.depth ▸ bp, frame1.depth ▸ bx⟩)
      (useB _ (frame1.usable (LocalOrigin.join_allows up ux))) n prefixes1 withinB
    exact ⟨foot.trans foot2, prefixes2⟩

/-- The common proposition binder branch preserves the captured type's prefix. -/
theorem propBinder_footprint {W names fs} (ih : CoreSpec W names fs)
    (binder : Scalar2FootprintContract W names (fun self p x =>
      Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs p (self, x))) :
    ScalarFootprintContract W names (propBinderBT fs) := by
  intro self p out call G Δ P inv hp bp up n prefixes within
  unfold propBinderBT at call
  obtain ⟨⟨r, en⟩, domain, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, bounded⟩ := ih.lam_domain_footprint self p _ domain G Δ P inv hp bp up n prefixes within
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | Ok d =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.lam_domain self p _ domain G Δ P inv hp bp up
    obtain ⟨D, hD, scopeD, useD, _⟩ := result1 d rfl
    obtain ⟨D', hD', withinD⟩ := bounded d rfl
    cases Reads.functional hD' hD
    obtain ⟨foot2, prefixes2⟩ := under_scalar_footprint
      { call_once := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs }
      binder en d p out call G1 Δ1 D P inv1 hD (hp.mono growth1)
      (scopeD _ (frame1.depth ▸ bp)) (frame1.depth ▸ bp)
      (useD _ (frame1.usable up))
      (by unfold Ghost.UsableVal; rw [ghost1.valBT hp]; exact frame1.usable up)
      n prefixes1 withinD within
    exact ⟨foot.trans foot2, prefixes2⟩

/-- The proposition-test callback composes typing, sort inspection and binder footprints. -/
theorem is_prop_type_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (binder : Scalar2FootprintContract W names (fun self p x =>
      Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs p (self, x))) :
    ScalarFootprintContract W names (fun self p =>
      Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once
        (Proof.Core.body fs) p self) := by
  intro self p out call G Δ P inv hp below usable n prefixes within
  dsimp only [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨view0, viewed, call⟩ := bind_eq_ok call
  obtain ⟨slot, slotted, call⟩ := bind_eq_ok call
  have hp0 := hp
  cases hp with
  | neutral hv hh hs =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    cases Result.ok_injective (viewed.symm.trans hv1)
    cases Result.ok_injective (slotted.symm.trans hv2)
    obtain ⟨⟨r1, en1⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bounded1⟩ := valueType self p _ typed G Δ _ inv hp0 below usable n prefixes within
    cases r1 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1⟩
    | Ok t =>
      obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := (ih.value_type.exact) self p _ typed G Δ _ inv hp0 below usable
      obtain ⟨T, hT, scopeT, useT, _⟩ := result1 t rfl
      obtain ⟨T', hT', withinT⟩ := bounded1 t rfl
      cases Reads.functional hT' hT
      obtain ⟨⟨r2, en2⟩, leveled, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := sort en1 t _ leveled G1 Δ1 T inv1 hT
        (scopeT _ (frame1.depth ▸ below)) (useT _ (frame1.usable usable)) n prefixes1 withinT
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2⟩
      | Ok l =>
        obtain ⟨⟨answer, en3⟩, compared, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have state := level_eq_prefix_state compared
        obtain ⟨G2, Δ2, _, _, inv2, _, result2⟩ := ih.sort_level en1 t _ leveled G1 Δ1 T inv1 hT
          (scopeT _ (frame1.depth ▸ below)) (useT _ (frame1.usable usable))
        obtain ⟨u, hu, _⟩ := result2 l rfl
        obtain ⟨_, growth3, _⟩ := (levelEqZero_of_worldBT W names) en2 l answer en3 G2 Δ2 u compared inv2 hu
        exact ⟨(foot1.trans foot2).trans (.of_eq (congrArg (·.contents) state.1)),
          prefixes2.transfer growth3 state.2.1 state.2.2⟩
  | pi hv henv | lamType hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    cases Result.ok_injective (viewed.symm.trans hv1)
    cases Result.ok_injective (slotted.symm.trans hv2)
    exact propBinder_footprint ih binder self p out (by unfold propBinderBT; convert call using 1)
      G Δ _ inv hp0 below usable n prefixes within
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    cases Result.ok_injective (viewed.symm.trans hv1)
    cases Result.ok_injective (slotted.symm.trans hv2)
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  | lam hv | nat hv | str hv | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    cases Result.ok_injective (viewed.symm.trans hv1)
    cases Result.ok_injective (slotted.symm.trans hv2)
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩

/-- Proposition testing retains its input prefix through reduction, cache lookup and guarded computation. -/
theorem is_prop_type_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (closure : ScalarFootprintContract W names (fun self p =>
      Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs p self)) :
    ScalarFootprintContract W names (Proof.Core.is_prop_type (Proof.Core.body fs)) := by
  intro self v out call G Δ a inv read below usable n prefixes within
  dsimp only [Proof.Core.is_prop_type, Proof.Core.body] at call
  obtain ⟨⟨r, en1⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := whnf self v _ reduced G Δ a inv read below usable n prefixes within
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1⟩
  | Ok p =>
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.whnf self v _ reduced G Δ a inv read below usable
    obtain ⟨P, hp, scopeP, useP, _⟩ := result1 p rfl
    obtain ⟨P', hp', withinP⟩ := bounded1 p rfl
    cases Reads.functional hp' hp
    have belowP := scopeP _ (frame1.depth ▸ below)
    have usableP := useP _ (frame1.usable usable)
    obtain ⟨found, queried, call⟩ := bind_eq_ok call
    cases found with
    | some b =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1⟩
    | none =>
      obtain ⟨⟨r2, en2⟩, guarded, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := scalar_guarded_footprint
        { call_once := Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs }
        id closure en1 p _ guarded G1 Δ1 P inv1 hp belowP usableP n prefixes1 withinP
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2⟩
      | Ok b =>
        obtain ⟨⟨_, props⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨(foot1.trans foot2).trans (.of_eq rfl),
          prefixes2.transfer (props_store_extendsBT _ props) rfl rfl⟩

end Kernel.Proof.Nbe
