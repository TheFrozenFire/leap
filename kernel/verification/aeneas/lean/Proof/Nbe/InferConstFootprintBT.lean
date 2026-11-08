import Proof.Nbe.InferConstBT
import Proof.Nbe.ConstLevelsPrimitiveBE
import Proof.Nbe.SubstListPrimitiveBE
import Proof.Nbe.PrefixOrigin

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- An independent semantic output fits every local prefix once its state footprint is bounded. -/
theorem EnginePost.independentFootprint {W names G Δ self out key rel n}
    (post : EnginePost W names G Δ self out (fun Δ' G' => ValOut key .independent rel Δ' G'))
    (foot : LocalFootprint n self out.2) : PrefixPost W names n self out := by
  obtain ⟨G1, Δ1, _, _, inv1, _, result⟩ := post
  refine ⟨foot, inv1.prefixes, fun v hv => ?_⟩
  obtain ⟨a, ha, _, origin, _⟩ := result v hv
  exact ⟨a, ha, ha.independentPrefix inv1.handles (LocalOrigin.refines_independentBT Δ1 origin) n⟩

/-- Constant-inference insertion changes only its constant cache. -/
theorem inferConstFinish_local_ids {self check e key t l r out}
    (call : inferConstFinishBT self check e key t l r = ok out) :
    out.2.s.local_ids = self.s.local_ids := by
  unfold inferConstFinishBT at call
  obtain ⟨i, _, call⟩ := bind_eq_ok call
  obtain ⟨storage, _, call⟩ := bind_eq_ok call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  split at call
  · cases check <;> dsimp! at call
    all_goals
      obtain ⟨tab, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
  · cases Result.ok_injective call
    rfl

/-- Constant-inference replay and scope revalidation create no term-level locals. -/
theorem inferConstHit_footprint {W names self check e n tus key t l old out G Δ subst bound} {σ : CEnv}
    (call : inferConstHitBT self check n key (t, l, old) = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Const n tus))
    (sub : (Rd.ofEngine names self).SubstReads subst σ.subst) (packed : table.pack subst e = ok key)
    (fact : ConstInferFactBT W G (Rd.ofEngine names self) subst e t l old) :
    PrefixPost W names bound self out := by
  apply (inferConstHit_specBT call inv node sub packed fact).independentFootprint
  obtain ⟨n', tus', us, f, T, _, _, _, levels, _⟩ := fact
  unfold inferConstHitBT at call
  dsimp only at call
  cases check with
  | false =>
    cases Result.ok_injective call
    exact .refl _ _
  | true =>
    change (if old != self.scope then do
      let (r, en) ← nbe.Engine.check_constant self n l
      match r with
      | .Ok _ => do
        let tab ← table.Table.insert (BuiltinCopy (nbe.V × nbe.List × Std.U32))
          (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
          en.s.const_infer key (t, l, en.scope)
        ok (core.result.Result.Ok t, { en with s := { en.s with const_infer := tab } })
      | .Err err => ok (core.result.Result.Err err, en)
      else ok (core.result.Result.Ok t, self)) = ok out at call
    split at call
    · obtain ⟨⟨r, en⟩, checked, call⟩ := bind_eq_ok call
      obtain ⟨eq, _⟩ := checkConstant_of_invBT W names self n l _ checked G Δ _ inv levels
      change en = self at eq
      subst en
      cases r with
      | Err err => cases Result.ok_injective call; exact .refl _ _
      | Ok unit =>
        obtain ⟨tab, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .of_eq rfl
    · cases Result.ok_injective call
      exact .refl _ _

/-- A constant-inference miss composes universe preparation with the independent declaration-type footprint. -/
theorem inferConstMiss_footprint {W names fs} (ih : CoreSpec W names fs)
    {self check env e n tus key out G Δ σ subst bound}
    (call : inferConstMissBT fs self check env e n key = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Const n tus))
    (read : EnvRep (Rd.ofEngine names self) env σ)
    (sub : (Rd.ofEngine names self).SubstReads subst σ.subst) (packed : table.pack subst e = ok key) :
    PrefixPost W names bound self out := by
  apply (inferConstMiss_specBT ih (constLevels_of_invBT W names) (substList_of_invBT W names)
    call inv node read sub packed).independentFootprint
  unfold inferConstMissBT at call
  obtain ⟨⟨ls, en1⟩, levels, call⟩ := bind_eq_ok call
  obtain ⟨us, _, inv1, growth1, hls, foot1⟩ := constLevels_inv inv node levels
  obtain ⟨⟨l, en2⟩, subst, call⟩ := bind_eq_ok call
  obtain ⟨inv2, _, hl, foot2⟩ := substList_inv inv1 (read.mono growth1) hls subst
  have foot02 := (foot1.trans foot2).mono (Nat.zero_le bound)
  obtain ⟨phase, guarded, call⟩ := bind_eq_ok call
  have guard := inferConstGuard_specBT guarded inv2 hl
  cases phase with
  | inr result =>
    cases Result.ok_injective call
    exact foot02.trans (.of_eq (congrArg (fun en => en.s.local_ids.contents) guard.1))
  | inl en3 =>
    obtain ⟨eq, _⟩ := guard
    subst en3
    obtain ⟨⟨r, en4⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨foot3, _, _⟩ := ih.const_type_footprint en2 n l _ typed G Δ _ inv2 hl bound inv2.prefixes
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact foot02.trans foot3
    | Ok t =>
      exact (foot02.trans foot3).trans (.of_eq (congrArg (fun tab => tab.contents) (inferConstFinish_local_ids call)))

/-- Constant inference retains every source prefix on cache hits and declaration-type misses. -/
theorem inferConst_footprint {W names fs} (ih : CoreSpec W names fs)
    {self check env e n tus out G Δ σ bound}
    (call : inferConstBranchBT fs self check env e n = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Const n tus))
    (read : EnvRep (Rd.ofEngine names self) env σ) : PrefixPost W names bound self out := by
  change (do
    let idx ← lift (UScalar.cast .Usize env)
    let nd ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode) self.s.envs idx
    let key ← table.pack nd.subst e
    let entry ← table.Table.get (BuiltinCopy (nbe.V × nbe.List × Std.U32))
      (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      self.s.const_infer key
    match entry with
    | none => inferConstMissBT fs self check env e n key
    | some hit => inferConstHitBT self check n key hit) = ok out at call
  obtain ⟨idx, cast, call⟩ := bind_eq_ok call
  simp only [lift] at cast
  cases Result.ok_injective cast
  obtain ⟨nd, ndCall, call⟩ := bind_eq_ok call
  have stored := vec_index ndCall
  rw [U32.cast_Usize_val_eq] at stored
  have raw : (Rd.ofEngine names self).envAt env = some ⟨nd.parent, nd.value, nd.len, nd.subst, nd.frame⟩ := by
    simp [Rd.envAt, Rd.ofEngine, stored]
  obtain ⟨nd', node', sub, len⟩ := read.node
  rw [raw] at node'
  cases node'
  obtain ⟨key, packed, call⟩ := bind_eq_ok call
  obtain ⟨entry, found, call⟩ := bind_eq_ok call
  cases entry with
  | none => exact inferConstMiss_footprint ih call inv node read sub packed
  | some entry =>
    rcases entry with ⟨t, l, scope⟩
    have nonempty := packed_nonemptyBT (NeedsBE.termIndexBelowMax_of_inv inv e _ node) packed
    obtain ⟨subst', e', n', tus', us, f, T, hk, hsub', hn', ha, hl, ht, hsc, ho, hct, hev⟩ :=
      inv.cache.constInfer key t l scope (table_getBT found nonempty)
    obtain ⟨hs, he⟩ := pack_inj ((pack_val packed).symm.trans hk)
    subst subst' e'
    exact inferConstHit_footprint call inv node sub packed
      ⟨n', tus', us, f, T, hsub', hn', ha, hl, ht, hsc, ho, hct, hev⟩

end Kernel.Proof.Nbe
