import Proof.Nbe.BinderFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A recursion guard preserves its callback's state footprint, including guard failure. -/
theorem scalar_guarded_footprint {α T W names}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result α nbe.Failure × nbe.Engine)) (capture : nbe.V → T)
    (safe : ScalarFootprintContract W names (fun self v => fn.call_once (capture v) self)) :
    ScalarFootprintContract W names (fun self v => nbe.Engine.guarded fn self (capture v)) := by
  intro self v out call G Δ a inv read below usable n prefixes bounded
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨depth', _, call⟩ := bind_eq_ok call
    obtain ⟨message, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    have result := safe { self with depth } v _ callback G Δ a
      (inv.recursionDepth depth) read below usable n prefixes bounded
    obtain ⟨depth', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact result

/-- Binder-level computation preserves the common prefix of the domain and instantiated body. -/
theorem typeLevelBinder_footprint {W names fs} (ih : CoreSpec W names fs)
    (level : ScalarFootprintContract W names (Proof.Core.type_level fs))
    (binder : ValueBinderLevelFootprintContract W names (fun en p x =>
      Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        fs p (en, x))) :
    ScalarFootprintContract W names (typeLevelBinderBT fs) := by
  intro self p out call G Δ P inv hp below usable n prefixes bounded
  unfold typeLevelBinderBT at call
  obtain ⟨⟨r1, en1⟩, domain, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := ih.lam_domain_footprint self p _ domain G Δ P inv hp below usable
    n prefixes bounded
  cases r1 with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1⟩
  | Ok d =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.lam_domain self p _ domain G Δ P inv hp below usable
    obtain ⟨D, hD, scopeD, useD, _⟩ := result1 d rfl
    obtain ⟨D', hD', withinD⟩ := bounded1 d rfl
    cases Reads.functional hD' hD
    have useP1 : G1.UsableVal Δ1 p := by
      unfold Ghost.UsableVal
      rw [ghost1.valBT hp]
      exact frame1.usable usable
    have useD1 := useD _ (frame1.usable usable)
    have belowD1 := scopeD _ (frame1.depth ▸ below)
    obtain ⟨⟨r2, en2⟩, leveled, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2⟩ := level en1 d _ leveled G1 Δ1 D inv1 hD belowD1 useD1 n prefixes1 withinD
    cases r2 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2⟩
    | Ok l =>
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ :=
        ih.type_level en1 d _ leveled G1 Δ1 D inv1 hD belowD1 useD1
      obtain ⟨u, hlu, _⟩ := result2 l rfl
      have useP2 : G2.UsableVal Δ2 p := by
        unfold Ghost.UsableVal
        rw [ghost2.valBT (hp.mono growth1)]
        exact frame2.usable useP1
      have useD2 : G2.UsableVal Δ2 d := by
        unfold Ghost.UsableVal
        rw [ghost2.valBT hD]
        exact frame2.usable useD1
      have belowP2 := (frame1.trans frame2).depth ▸ below
      have belowD2 := frame2.depth ▸ belowD1
      obtain ⟨⟨r3, en3⟩, under, call⟩ := bind_eq_ok call
      have safe := under_value_level_footprint
        { call_once := Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs }
        binder under inv2 (hD.mono growth2) (hp.mono (growth1.trans growth2)) belowD2 belowP2 useD2 useP2 withinD bounded
      obtain ⟨foot3, prefixes3, _⟩ := safe
      cases r3 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩
      | Ok r =>
        obtain ⟨G3, Δ3, _, _, inv3, growth3, result3⟩ :=
          under_type_level_spec W names fs ih.type_level_closure_closure_call_once en2 d p _ under G2 Δ2 D P inv2
            (hD.mono growth2) (hp.mono (growth1.trans growth2)) belowD2 belowP2 useD2 useP2
        obtain ⟨v, hrv, _⟩ := result3 r rfl
        obtain ⟨⟨i, universes⟩, imax, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨inv4, _, _⟩ := (universeConstructors_of_invBT W names).2 en3 l r i universes G3 Δ3 u v imax inv3
          (growth3.lvl hlu) hrv
        exact ⟨((foot1.trans foot2).trans foot3).trans (.of_eq rfl), inv4.prefixes⟩

/-- The type-level closure inspects only its reduced value, domain and fresh body. -/
theorem type_level_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (valueType : ValFootprintContract W names (Proof.Core.value_type fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (level : ScalarFootprintContract W names (Proof.Core.type_level fs))
    (binder : ValueBinderLevelFootprintContract W names (fun en p x =>
      Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs p (en, x))) :
    ScalarFootprintContract W names (fun self v =>
      Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
        (Proof.Core.body fs) v self) := by
  intro self v out call G Δ a inv read below usable n prefixes bounded
  dsimp only [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ := whnf self v _ reduced G Δ a inv read below usable n prefixes bounded
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1⟩
  | Ok p =>
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.whnf self v _ reduced G Δ a inv read below usable
    obtain ⟨P, hp, scopeP, useP, _⟩ := result1 p rfl
    obtain ⟨P', hp', withinP⟩ := result p rfl
    cases Reads.functional hp' hp
    have belowP := scopeP _ (frame1.depth ▸ below)
    have usableP := useP _ (frame1.usable usable)
    have finish : LocalFootprint n en out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) →
        LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) :=
      fun safe => ⟨foot.trans safe.1, safe.2⟩
    apply finish
    obtain ⟨view0, viewed, call⟩ := bind_eq_ok call
    obtain ⟨slot, slotted, call⟩ := bind_eq_ok call
    have hp0 := hp
    cases hp with
    | neutral hv hh hsp =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      obtain ⟨⟨r1, en1⟩, typed, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2, bounded2⟩ := valueType en p _ typed G1 Δ1 _ inv1 hp0 belowP usableP n prefixes1 withinP
      cases r1 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot2, prefixes2⟩
      | Ok t =>
        obtain ⟨G2, Δ2, _, frame2, inv2, _, result2⟩ := (ih.value_type.exact) en p _ typed G1 Δ1 _ inv1 hp0 belowP usableP
        obtain ⟨T, hT, scopeT, useT, _⟩ := result2 t rfl
        obtain ⟨T', hT', withinT⟩ := bounded2 t rfl
        cases Reads.functional hT' hT
        obtain ⟨foot3, prefixes3⟩ := sort en1 t out call G2 Δ2 T inv2 hT (scopeT _ (frame2.depth ▸ belowP))
          (useT _ (frame2.usable usableP)) n prefixes2 withinT
        exact ⟨foot2.trans foot3, prefixes3⟩
    | pi hv henv | lamType hv hd henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      exact typeLevelBinder_footprint ih level binder en p out
        (by unfold typeLevelBinderBT; convert call using 1) G1 Δ1 _ inv1 hp0 belowP usableP n prefixes1 withinP
    | sort hv hl =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      obtain ⟨⟨i, universes⟩, succ, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨inv2, _, _⟩ := (universeConstructors_of_invBT W names).1 en _ i universes G1 Δ1 _ succ inv1 hl
      exact ⟨.of_eq rfl, inv2.prefixes⟩
    | lam hv | nat hv | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have eq := Result.ok_injective (viewed.symm.trans hv1)
      subst view0
      have eq := Result.ok_injective (slotted.symm.trans hv2)
      subst slot
      obtain ⟨err, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes1⟩

/-- Type-level computation inherits its guarded closure's state footprint. -/
theorem type_level_footprint_body {W names fs}
    (closure : ScalarFootprintContract W names (fun self v =>
      Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs v self)) :
    ScalarFootprintContract W names (Proof.Core.type_level (Proof.Core.body fs)) := by
  exact scalar_guarded_footprint
    { call_once := Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs }
    id closure

end Kernel.Proof.Nbe
