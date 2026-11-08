import Proof.Nbe.PrefixContracts
import Proof.Nbe.TypingBodies
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Full inference under a supplied binder argument preserves its captures' common local prefix. -/
theorem infer_compound_closure_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (infer : InferPrefixContract W names (Proof.Core.infer fs)) :
    InferBinderPrefixContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) := by
  intro self env body a out call G Δ σ ca inv henv ha hb hba hu hua terms memos n prefixes term within argWithin
  dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
  obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
    extend_spec names self env a inner en σ ca inv.store.extended extended henv ha
  obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
    inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
      (EnvRep.isSome henv) (Reads.isSome ha) hu hua
  have memos1 := memos.transfer growth (.of_eq rfl rfl rfl rfl)
  obtain ⟨⟨foot, prefixes1, result⟩, memos2⟩ := infer true _ inner body out call G1 Δ (σ.push ca)
    inv1 reading (hb.push hba) usable terms memos1 n (prefixes.transfer growth rfl rfl) term
      (within.push argWithin)
  exact ⟨⟨(LocalFootprint.of_eq rfl).trans foot, prefixes1, result⟩, memos2⟩

/-- The checked-lambda callback is the same full-inference binder operation. -/
theorem checked_type_closure_closure_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (infer : InferPrefixContract W names (Proof.Core.infer fs)) :
    InferBinderPrefixContract W names (fun self env body a =>
      Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) :=
  infer_compound_closure_prefix_body W names fs infer

end Kernel.Proof.Nbe
