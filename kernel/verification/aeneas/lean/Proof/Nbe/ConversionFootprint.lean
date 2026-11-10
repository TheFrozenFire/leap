import Proof.Nbe.Conversion
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Type conversion preserves its operands' common prefix while saving and restoring probe controls. -/
theorem conv_types_footprint_body {W names fs}
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv_types (Proof.Core.body fs)) := by
  intro self x y out call G Δ X Y inv hx hy bx by_ ux uy n prefixes withinX withinY
  dsimp only [Proof.Core.conv_types, Proof.Core.body] at call
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok, core.option.Option.take] at call
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact conv _ x y _ compared G Δ X Y (inv.probeControls none false) hx hy bx by_ ux uy
      n prefixes withinX withinY

/-- Full inference of a lambda body preserves the captures' and supplied argument's common prefix. -/
theorem body_type_footprint_body {W names fs}
    (infer : InferFootprintContract W names (Proof.Core.infer fs)) :
    Val2FootprintContract W names (Proof.Core.body_type (Proof.Core.body fs)) := by
  intro self p arg out call G Δ P A inv hp ha bp ba up ua n prefixes within argWithin
  have hp0 := hp
  cases hp with
  | @lam _ dom env body σ hv henv =>
    obtain ⟨slot, stored, raw⟩ := Option.map_eq_some_iff.mp hv
    have parts := inv.handles.slots p slot stored
    rw [raw] at parts
    dsimp only [Proof.Core.body_type, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
      extend_spec names self env arg inner en σ A inv.store.extended extended henv ha
    obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
      inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
        (EnvRep.isSome henv) (Reads.isSome ha) (parts.2.1 _ up) ua
    obtain ⟨foot, prefixes1, result⟩ := infer true _ inner body out call G1 Δ (σ.push A)
      inv1 reading (bp.push ba) usable (inv.termScopes.closures p _ hv up).2 n
        (prefixes.transfer growth rfl rfl) within.2.2 (within.2.1.push argWithin)
    exact ⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩
  | neutral hv | pi hv | lamType hv | sort hv | nat hv | str hv | unused hv =>
    dsimp only [Proof.Core.body_type, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp [hv1, hv2] at call

end Kernel.Proof.Nbe
