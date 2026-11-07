import Proof.Nbe.InferConstMissBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Constant-cache hits recheck safety and universes when the checking scope
changes, and then replace the stamp while retaining the cached declaration type. -/
theorem inferConstHit_specBT {W names} (hcheck : CheckConstantBT W names)
    {self check e n tus key t l old out G Δ σ subst}
    (h : inferConstHitBT self check n key (t, l, old) = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Const n tus))
    (hsub : (Rd.ofEngine names self).SubstReads subst σ.subst) (hp : table.pack subst e = ok key)
    (hfact : ConstInferFactBT W G (Rd.ofEngine names self) subst e t l old) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  obtain ⟨n', tus', us, f, T, hsub', hn', ha, hl, ht, hsc, ho, hct, hev⟩ := hfact
  rw [hn] at hn'
  cases hn'
  have hσ := Rd.SubstReads.functional hsub hsub'
  subst f
  have cached : ∀ check, (check = true → old = self.scope ∨ old = nbe.ANY_SCOPE) →
      EnginePost W names G Δ self (.Ok t, self) (fun Δ' G' =>
        ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
    intro check hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by
      cases h
      exact ⟨T, ht, fun k _ => hsc k, by rw [ho]; exact .refl _, (hev σ rfl).atStampBT hi hc⟩⟩
  unfold inferConstHitBT at h
  dsimp only at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact cached false (fun he => by cases he)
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
      else ok (core.result.Result.Ok t, self)) = ok out at h
    split at h
    · obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
      obtain ⟨hen, hchecked⟩ := hcheck self n l _ hc G Δ (us.map fun u φ => u (σ.subst φ)) hi hl
      change en = self at hen
      subst en
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h⟩
      | Ok unit =>
        have hc := hchecked rfl
        have hnew := constInferFactBT (check := true) hi hsub hn ha hl ht hsc ho hct (fun _ => hc)
        obtain ⟨tab, htab, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hi1 := hi.insertConstInferBT hp hnew htab
        have hs1 := const_inferStoreExtendsBT (Rd.ofEngine names self) tab
        have hat := inferConstAtBT (check := true) hn ha hct (fun _ => hc)
        exact ⟨G, Δ, .refl _ _, .refl _, hi1, hs1, fun _ h => by
          cases h
          exact ⟨T, ht.mono hs1, fun k _ => hsc k, by rw [ho]; exact .refl _, hat⟩⟩
    · rename_i hstamp
      have heq : old = self.scope := by simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hstamp
      cases Result.ok_injective h
      exact cached true (fun _ => Or.inl heq)

/-- Constant inference indexes its cache by the environment's universe
substitution, revalidates checked hits, and populates base-term misses. -/
theorem inferConst_specBT {W names fs} (ih : CoreSpec W names fs)
    (hlevels : ConstLevelsBT W names) (hsubst : SubstListBT W names) (hcheck : CheckConstantBT W names)
    (hbound : EnvAllocationBoundsBT W names)
    {self check env e n tus out G Δ σ}
    (h : inferConstBranchBT fs self check env e n = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Const n tus)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  change (do
    let idx ← lift (UScalar.cast .Usize env)
    let node ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode) self.s.envs idx
    let key ← table.pack node.subst e
    let entry ← table.Table.get (BuiltinCopy (nbe.V × nbe.List × Std.U32))
      (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      self.s.const_infer key
    match entry with
    | none => inferConstMissBT fs self check env e n key
    | some hit => inferConstHitBT self check n key hit) = ok out at h
  obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnode' := vec_index hnode
  rw [U32.cast_Usize_val_eq] at hnode'
  have henv : (Rd.ofEngine names self).envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
    simp [Rd.envAt, Rd.ofEngine, hnode']
  obtain ⟨nd, hnd, hsub, hlen⟩ := he.node
  rw [henv] at hnd
  cases hnd
  obtain ⟨key, hp, h⟩ := bind_eq_ok h
  obtain ⟨entry, hentry, h⟩ := bind_eq_ok h
  have hresult : EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
    cases entry with
    | none => exact inferConstMiss_specBT ih hlevels hsubst hcheck h hi hn he hsub hp
    | some pair =>
      rcases pair with ⟨t, l, stamp⟩
      have hne := packed_nonemptyBT ((hbound self G Δ env σ hi he).2 _ henv) hp
      have hentry' := table_getBT hentry hne
      obtain ⟨subst', e', n', tus', us, f, T, hk, hsub', hn', ha, hl, ht, hsc, ho, hct, hev⟩ :=
        hi.cache.constInfer key t l stamp hentry'
      obtain ⟨hs, heq⟩ := pack_inj ((pack_val hp).symm.trans hk)
      subst subst' e'
      exact inferConstHit_specBT hcheck h hi hn hsub hp ⟨n', tus', us, f, T, hsub', hn', ha, hl, ht, hsc, ho, hct, hev⟩
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hresult
  refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
  obtain ⟨T, hT, hsc, ho, hat⟩ := hq1 t ht
  have horig := LocalOrigin.Refines.independent (G.termOrigin W Δ env e)
  exact ⟨T, hT, hsc, ho.trans horig, hat.restrict horig⟩

end Kernel.Proof.Nbe
