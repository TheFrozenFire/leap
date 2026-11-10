import Proof.Nbe.PrefixContracts
import Proof.Nbe.TypingBodies
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Binder inference followed by sort inspection preserves the argument's and captures' local prefix. -/
theorem inferLevelBinder_prefix {W names fs} (ih : CoreSpec W names fs) (check : Bool)
    (infer : InferPrefixContract W names (Proof.Core.infer fs))
    (sort : LevelPrefixContract W names (Proof.Core.sort_level fs)) :
    InferLevelBinderPrefixContract W names (inferLevelBinderBT fs check) := by
  intro self env body a out call G Δ σ ca inv henv ha hb hba hu hua terms memos n prefixes term within argWithin
  unfold inferLevelBinderBT at call
  obtain ⟨⟨inner, en⟩, extended, call⟩ := bind_eq_ok call
  obtain ⟨growth, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
    extend_spec names self env a inner en σ ca inv.store.extended extended henv ha
  obtain ⟨G1, inv1, _, _, _, _, usable, _⟩ :=
    inv.extend growth ready (extend_clearable inv.clearable extended).extended old fresh entries returned
      (EnvRep.isSome henv) (Reads.isSome ha) hu hua
  have memos1 := memos.transfer growth (.of_eq rfl rfl rfl rfl)
  obtain ⟨⟨r, en1⟩, inferred, call⟩ := bind_eq_ok call
  obtain ⟨⟨foot, prefixes1, result⟩, memos2⟩ := infer check _ inner body _ inferred G1 Δ (σ.push ca)
    inv1 reading (hb.push hba) usable terms memos1 n (prefixes.transfer growth rfl rfl) term
      (within.push argWithin)
  have foot0 := (LocalFootprint.of_eq rfl).trans foot
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot0, prefixes1, memos2, fun _ _ => trivial⟩
  | Ok t =>
    obtain ⟨G2, Δ2, hg2, hf2, inv2, growth2, result2⟩ :=
      ih.infer _ check inner body _ inferred G1 Δ (σ.push ca) inv1 reading (hb.push hba) usable terms
    obtain ⟨T, hT, scopeBound, usableT, _⟩ := result2 t rfl
    obtain ⟨T', hT', bounded⟩ := result t rfl
    cases Reads.functional hT' hT
    obtain ⟨foot2, prefixes2, memos3, result3⟩ := sort en1 t out call G2 Δ2 T inv2 hT
      (scopeBound _ (hf2.depth ▸ (hb.push hba))) (usableT _ (hf2.allows (LocalOrigin.join_allows usable (termOrigin_allows W Δ body)))) memos2 n prefixes1 bounded
    exact ⟨foot0.trans foot2, prefixes2, memos3, result3⟩

/-- The checked-Pi callback inherits its binder inference and sort-inspection footprint. -/
theorem checked_type_closure_closure_1_prefix_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferPrefixContract W names (Proof.Core.infer fs))
    (sort : LevelPrefixContract W names (Proof.Core.sort_level fs)) :
    InferLevelBinderPrefixContract W names (fun self env body a =>
      Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once
        (Proof.Core.body fs) (env, body) (self, a)) := by
  intro self env body a out call
  dsimp only [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  apply inferLevelBinder_prefix ih true infer sort self env body a out ?_
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert call using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en true inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

/-- The inference-Pi callback preserves the prefix at its captured checking grade. -/
theorem infer_compound_closure_1_prefix_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferPrefixContract W names (Proof.Core.infer fs))
    (sort : LevelPrefixContract W names (Proof.Core.sort_level fs)) (check : Bool) :
    InferLevelBinderPrefixContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
        (Proof.Core.body fs) (env, check, body) (self, a)) := by
  intro self env body a out call
  dsimp only [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  apply inferLevelBinder_prefix ih check infer sort self env body a out ?_
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert call using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en check inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

end Kernel.Proof.Nbe
