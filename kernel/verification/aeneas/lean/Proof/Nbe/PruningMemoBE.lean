import Proof.Nbe.FrameStoreInvariantBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A pruning memo write changes no immutable environment core. -/
theorem envAt_setPruned (R : Rd) {env : nbe.EnvId} {node : nbe.EnvNode}
    (source : R.s.envs.val[env.val]? = some node) (mask : U64) (target : nbe.EnvId) (e) :
    Rd.envAt ⟨R.names, {R.s with envs := (R.s.envs.set (UScalar.cast .Usize env)
      {node with pruned_mask := mask, pruned := target})}, R.environment⟩ e = R.envAt e := by
  by_cases eq : e.val = env.val
  · simp [Rd.envAt, alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq, eq, source,
      (List.getElem?_eq_some_iff.mp source).1, (List.getElem?_eq_some_iff.mp source).2]
  · simp [Rd.envAt, alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq, List.getElem?_set, eq]

/-- Exact pruning evidence can be recorded without changing any represented value or environment. -/
theorem Inv.setPruned {W G Δ names self env node mask target σ τ}
    (h : Inv W G Δ names self) (source : self.s.envs.val[env.val]? = some node)
    (sourceRead : EnvRep (Rd.ofEngine names self) env σ)
    (targetRead : EnvRep (Rd.ofEngine names self) target τ)
    (assignment : τ.subst = σ.subst)
    (cells : ∀ i, τ.cell i = if mask.val.testBit i then σ.cell i else none)
    (origin : (G.handles.env target).Refines (G.handles.env env)) :
    Inv W G Δ names {self with s := {self.s with envs := (self.s.envs.set (UScalar.cast .Usize env)
      {node with pruned_mask := mask, pruned := target})}} := by
  let envs := self.s.envs.set (UScalar.cast .Usize env) ({node with pruned_mask := mask, pruned := target})
  let R := Rd.ofEngine names self
  let R' := R.captureStore envs self.s.frames self.s.frame_values self.s.frame_ids
  have core : ∀ e, R'.envAt e = R.envAt e := envAt_setPruned R source mask target
  have growth : StoreExtends R R' :=
    ⟨.refl _, .refl _, fun _ _ h => h, fun e n hn => (core e).symm ▸ hn,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩
  have before : ∀ e nd, envs.val[e.val]? = some nd → e ≠ env → self.s.envs.val[e.val]? = some nd := by
    intro e nd hn ne
    have ne' : e.val ≠ env.val := fun he => ne (UScalar.eq_of_val_eq he)
    simpa [envs, alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq, List.getElem?_set, ne'] using hn
  have written : ∀ nd, envs.val[env.val]? = some nd → nd = ({node with pruned_mask := mask, pruned := target}) := by
    intro nd hn
    simpa [envs, alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq,
      (List.getElem?_eq_some_iff.mp source).1] using hn.symm
  have frames : ∀ hh f, TableHas self.s.frame_ids hh f →
      ∃ nd fr σ, R'.envAt f = some nd ∧ nd.frame ≠ nbe.NONE ∧ R'.s.frames.val[nd.frame.val]? = some fr ∧
        EnvRep R' f σ ∧
        (∀ i v, i < nd.len.val → fr.mask.val.testBit i → frameValue R'.s fr i = some v → (R'.slotVal v).isSome) ∧
        ∀ δ, (∀ i v, i < nd.len.val → fr.mask.val.testBit i → frameValue R'.s fr i = some v →
          (G.handles.val v).Allows δ) → (G.handles.env f).Allows δ := by
    intro hh f hit
    obtain ⟨nd, fr, σ, hn, hf, hfr, hr, hv, ho⟩ := h.cache.frameIds hh f hit
    exact ⟨nd, fr, σ, growth.envs _ _ hn, hf, hfr, hr.mono growth, hv, ho⟩
  have pruned : ∀ e nd, envs.val[e.val]? = some nd → nd.pruned ≠ nbe.ROOT →
      ∃ σ τ, EnvRep R' e σ ∧ EnvRep R' nd.pruned τ ∧ τ.subst = σ.subst ∧
        (∀ i, τ.cell i = if nd.pruned_mask.val.testBit i then σ.cell i else none) ∧
        (G.handles.env nd.pruned).Refines (G.handles.env e) := by
    intro e nd hn hp
    by_cases eq : e = env
    · subst e
      cases written nd hn
      exact ⟨σ, τ, sourceRead.mono growth, targetRead.mono growth, assignment, cells, origin⟩
    · obtain ⟨σ, τ, hs, ht, ha, hc, ho⟩ := h.cache.pruned e nd (before e nd hn eq) hp
      exact ⟨σ, τ, hs.mono growth, ht.mono growth, ha, hc, ho⟩
  have handles : HandlesOK W G.handles R' := h.handles.captureStore envs _ _ _ growth (by
    intro e nd hn
    have raw : R'.envAt e = some ⟨nd.parent, nd.value, nd.len, nd.subst, nd.frame⟩ := by
      simp [R', Rd.captureStore, Rd.envAt, hn]
    rw [core e] at raw
    exact h.handles.envAt_grow h.store.frameStorage growth raw)
  have storage : FrameStorage R' := by
    intro e nd hn hf
    change envs.val[e.val]? = some nd at hn
    have raw : R.envAt e = some ⟨nd.parent, nd.value, nd.len, nd.subst, nd.frame⟩ := by
      rw [← core e]
      simp [R', Rd.captureStore, Rd.envAt, hn]
    obtain ⟨nd0, hn0, eq⟩ := Option.map_eq_some_iff.mp raw
    have frameEq := congrArg Rd.EnvCore.frame (Option.some.inj (congrArg some eq))
    have old : nd0.frame = nd.frame := frameEq
    simpa only [R', R, Rd.captureStore, frameValue, ← old] using h.store.frameStorage e nd0 hn0 (by simpa only [old] using hf)
  have extended : ExtendedOK R' := by
    intro k e ht
    obtain ⟨parent, value, nd, pn, hk, he, hp, hn, hv, hf, hl, hs⟩ := h.store.extended k e ht
    exact ⟨parent, value, nd, pn, hk, growth.envs _ _ he, growth.envs _ _ hp, hn, hv, hf, hl, hs⟩
  exact h.captureStore envs _ _ _ growth
    (h.cache.captureStore envs _ _ _ growth frames pruned) handles storage extended
    (by simpa [envs] using h.store.bounds.envs) h.clearable.frameIds

end Kernel.Proof.Nbe
