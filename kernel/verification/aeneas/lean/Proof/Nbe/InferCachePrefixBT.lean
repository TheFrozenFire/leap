import Proof.Nbe.InferCachedBT
import Proof.Nbe.PrefixContracts
import Proof.Nbe.MemoPrefixTables

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Inference's recursion guard preserves the source prefix and all memo certificates. -/
theorem guarded_infer_prefix {W names fs}
    (closure : InferPrefixContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        fs (check, env, e) self)) (check : Bool) :
    EvalPrefixContract W names (fun self env e => nbe.Engine.guarded
      { call_once := Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs }
      self (check, env, e)) := by
  intro self env e out call G Δ σ inv read below usable terms memos n prefixes term within
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨depth', _, call⟩ := bind_eq_ok call
    obtain ⟨message, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨⟨.refl _ _, prefixes, fun _ he => by cases he⟩, memos⟩
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    have result := closure check { self with depth } env e _ callback G Δ σ
      (inv.recursionDepth depth) read below usable terms memos n prefixes term within
    obtain ⟨depth', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact result

/-- An inference-cache hit stays in every prefix containing its source and normalized captures. -/
theorem inferCacheGet_prefix {W names self check env e stamp free out G Δ σ n}
    (bound : e.val < U32.max)
    (call : inferCacheGetBT self check env e stamp free = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    match out with
    | .inl (store, key) => store = self.s ∧ key = env
    | .inr result => ValuePrefixPost W names n self result := by
  unfold inferCacheGetBT at call
  cases free with
  | true => cases Result.ok_injective call; exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨key, packed, call⟩ := bind_eq_ok call
    obtain ⟨entry, found, call⟩ := bind_eq_ok call
    obtain ⟨phase, selected, call⟩ := bind_eq_ok call
    have replay : ∀ t old, entry = some (t, old) →
        ValuePrefixPost W names n self (.Ok t, self) := by
      intro t old hit
      have stored := table_getBT (hit ▸ found) (packed_nonemptyBT bound packed)
      exact ⟨⟨.refl _ _, prefixes, fun r hr => by
        cases hr
        exact (memos.infer key t old stored).replay (pack_val packed) read term within⟩, memos⟩
    cases entry with
    | none =>
      cases Result.ok_injective selected
      cases Result.ok_injective call
      exact ⟨rfl, rfl⟩
    | some entry =>
      rcases entry with ⟨t, old⟩
      cases check with
      | false =>
        cases Result.ok_injective selected
        cases Result.ok_injective call
        exact replay t old rfl
      | true =>
        change (if old = stamp then ok (.inr (.Ok t, self)) else ok (.inl ())) = ok phase at selected
        split at selected
        · cases Result.ok_injective selected
          cases Result.ok_injective call
          exact replay t old rfl
        · cases Result.ok_injective selected
          cases Result.ok_injective call
          exact ⟨rfl, rfl⟩

/-- A successful compound-inference run records the callback's bound at every source prefix. -/
theorem inferCacheRun_prefix {W names fs} (ih : CoreSpec W names fs)
    (closure : InferPrefixContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        fs (check, env, e) self))
    {self check env e stamp free out G Δ σ n}
    (call : inferCacheRunBT fs self check env e stamp free = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (terms : TermScoped W Δ.termLocals.length e)
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    ValuePrefixPost W names n self out := by
  unfold inferCacheRunBT at call
  obtain ⟨⟨r, en⟩, invoked, call⟩ := bind_eq_ok call
  have safe := guarded_infer_prefix closure check self env e _ invoked G Δ σ
    inv read below usable terms memos
  obtain ⟨⟨foot, prefixes1, result⟩, memos1⟩ := safe n prefixes term within
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨⟨foot, prefixes1, fun _ hr => by cases hr⟩, memos1⟩
  | Ok t =>
    cases free with
    | true =>
      cases Result.ok_injective call
      exact ⟨⟨foot, prefixes1, result⟩, memos1⟩
    | false =>
      obtain ⟨key, packed, call⟩ := bind_eq_ok call
      obtain ⟨infer, inserted, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have semantic := guarded_postBT inv invoked (fun depth out invoked =>
        ih.infer_closure_call_once { self with depth } check env e out invoked G Δ σ
          (inv.setDepthBT depth) read below usable terms)
      obtain ⟨G1, Δ1, _, _, inv1, growth, _⟩ := semantic
      obtain ⟨T, reads, bounded⟩ := result t rfl
      have certificate : MemoTermPrefix W (Rd.ofEngine names en) key t := by
        refine ⟨env, e, σ, T, pack_val packed, read.mono growth, reads, fun m term within => ?_⟩
        obtain ⟨T', reads', bounded'⟩ := (safe m prefixes term within).1.2.2 t rfl
        exact Reads.functional reads' reads ▸ bounded'
      have write := inferStoreExtendsBT (Rd.ofEngine names en) infer
      exact ⟨⟨foot.trans (.of_eq rfl), prefixes1.transfer write rfl rfl,
        fun r hr => by cases hr; exact ⟨T, reads.mono write, bounded⟩⟩,
        memos1.insertInfer certificate inserted⟩

end Kernel.Proof.Nbe
