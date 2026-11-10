import Proof.Nbe.PrefixContracts
import Proof.Nbe.TypingBodies
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Instantiation evaluates a Pi body or infers a delayed lambda type within its captures' common prefix. -/
theorem instantiate_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (eval : EvalPrefixContract W names (Proof.Core.eval fs))
    (infer : InferPrefixContract W names (Proof.Core.infer fs)) :
    Value2PrefixContract W names (Proof.Core.instantiate (Proof.Core.body fs)) := by
  intro self p arg out call G Δ P A inv hp ha bp ba up ua memos n prefixes within argWithin
  cases hp with
  | @pi _ dom env body σ hv henv =>
    obtain ⟨slot, stored, raw⟩ := Option.map_eq_some_iff.mp hv
    have parts := inv.handles.slots p slot stored
    rw [raw] at parts
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
      extend_spec names self env arg inner en σ A inv.store.extended extended henv ha
    obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
      inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
        (EnvRep.isSome henv) (Reads.isSome ha) (parts.2.1 _ up) ua
    have memos1 := memos.transfer growth (.of_eq rfl rfl rfl rfl)
    obtain ⟨⟨foot, prefixes1, result⟩, memos2⟩ := eval _ inner body out call G1 Δ (σ.push A)
      inv1 reading (bp.push ba) usable (inv.termScopes.closures p _ hv up).2 memos1 n
        (prefixes.transfer growth rfl rfl) within.2.2 (within.2.1.push argWithin)
    exact ⟨⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩, memos2⟩
  | @lamType _ dom env body D σ hv hd henv =>
    obtain ⟨slot, stored, raw⟩ := Option.map_eq_some_iff.mp hv
    have parts := inv.handles.slots p slot stored
    rw [raw] at parts
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at call
    obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
    obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
      extend_spec names self env arg inner en σ A inv.store.extended extended henv ha
    obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
      inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
        (EnvRep.isSome henv) (Reads.isSome ha) (parts.2.2.2.1 _ up) ua
    have memos1 := memos.transfer growth (.of_eq rfl rfl rfl rfl)
    obtain ⟨⟨foot, prefixes1, result⟩, memos2⟩ := infer false _ inner body out call G1 Δ (σ.push A)
      inv1 reading (bp.2.push ba) usable (inv.termScopes.closures p _ hv up) memos1 n
        (prefixes.transfer growth rfl rfl) within.2.2 (within.2.1.push argWithin)
    exact ⟨⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩, memos2⟩
  | neutral hv | lam hv | sort hv | nat hv | str hv | unused hv =>
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at call
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp [hv1, hv2] at call

end Kernel.Proof.Nbe
