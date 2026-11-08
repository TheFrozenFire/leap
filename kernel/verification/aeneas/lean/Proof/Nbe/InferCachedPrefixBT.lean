import Proof.Nbe.InferCachePrefixBT
import Proof.Nbe.KeyEnvMemoPrefix

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Optional inference-key normalization preserves captures and every memo-prefix certificate. -/
theorem inferKey_prefix {W names} (key : KeyEnvBT W names)
    (keyPrefix : NeedsBE.KeyEnvPrefixSpec W names)
    {self env e free out G Δ σ n}
    (call : inferKeyBT self env e free = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : σ.LocalPrefix W n) :
    match out with
    | .inl (en, env') => LocalFootprint n self en ∧ StorePrefixInv W (Rd.ofEngine names en) ∧
        MemoPrefixes W (Rd.ofEngine names en) ∧ PrefixEnvReads W n (Rd.ofEngine names en) env'
    | .inr result => ValuePrefixPost W names n self result := by
  unfold inferKeyBT at call
  cases free with
  | true =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, memos, σ, read, within⟩
  | false =>
    obtain ⟨⟨r, en⟩, normalized, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, result⟩ :=
      keyPrefix self env e _ normalized G Δ σ inv read below usable n prefixes within
    obtain ⟨_, _, _, _, _, growth, _⟩ := key self env e _ G Δ σ normalized inv read below usable
    have memos1 := memos.key_env normalized growth
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨⟨foot, prefixes1, fun _ he => by cases he⟩, memos1⟩
    | Ok env' =>
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, memos1, result env' rfl⟩

/-- Compound inference composes normalization, memo replay and guarded insertion at its source prefix. -/
theorem inferCached_prefix {W names fs} (ih : CoreSpec W names fs)
    (key : KeyEnvBT W names) (keyPrefix : NeedsBE.KeyEnvPrefixSpec W names)
    (closure : InferPrefixContract W names (fun self check env e =>
      Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        fs (check, env, e) self))
    {self check env e view out G Δ σ n} (bound : e.val < U32.max)
    (call : inferCachedBranchBT fs self check env e view = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (terms : TermScoped W Δ.termLocals.length e)
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    ValuePrefixPost W names n self out := by
  change (do
    let free ← nbe.View.has_free view e
    let phase ← inferKeyBT self env e free
    match phase with
    | .inl pair => do
      let (en, env') := pair
      let stamp ← inferStampBT en check e
      let cached ← inferCacheGetBT en check env' e stamp free
      match cached with
      | .inl pair => do
        let (store, key') := pair
        inferCacheRunBT fs { en with s := store } check key' e stamp free
      | .inr result => ok result
    | .inr result => ok result) = ok out at call
  obtain ⟨free, _, call⟩ := bind_eq_ok call
  obtain ⟨phase, normalized, call⟩ := bind_eq_ok call
  have safe := inferKey_prefix key keyPrefix normalized inv read below usable memos prefixes within
  have semantic := inferKey_specBT key normalized inv read below usable
  cases phase with
  | inr result => cases Result.ok_injective call; exact safe
  | inl phase =>
    rcases phase with ⟨en1, env'⟩
    obtain ⟨foot1, prefixes1, memos1, σp, readp, withinp⟩ := safe
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := semantic
    obtain ⟨σ', read1, below1, usable1, _⟩ := result1 env' rfl
    cases Reads.functional readp read1
    obtain ⟨stamp, _, call⟩ := bind_eq_ok call
    obtain ⟨cached, found, call⟩ := bind_eq_ok call
    have replay := inferCacheGet_prefix bound found inv1 read1 memos1 prefixes1 term withinp
    have tail : ValuePrefixPost W names n en1 out := by
      cases cached with
      | inr result => cases Result.ok_injective call; exact replay
      | inl pair =>
        rcases pair with ⟨store, key'⟩
        obtain ⟨hs, hk⟩ := replay
        subst store key'
        exact inferCacheRun_prefix ih closure call inv1 read1 (below1 _ (frame1.depth ▸ below))
          (usable1 _ (frame1.allows usable)) (frame1.termLocals ▸ terms)
          memos1 prefixes1 term withinp
    exact ⟨⟨foot1.trans tail.1.1, tail.1.2⟩, tail.2⟩

end Kernel.Proof.Nbe
