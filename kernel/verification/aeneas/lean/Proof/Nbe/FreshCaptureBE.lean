import Proof.Nbe.CaptureAppendBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A fresh packed frame and its interning entry retain the exact copied captures and their joined origin. -/
theorem Inv.freshCapture {W G Δ names self env σ target nd fr width mask copied}
    (h : Inv W G Δ names self) (source : EnvRep (Rd.ofEngine names self) env σ)
    (copy : List.Forall₂ (EnvCell (Rd.ofEngine names self) env) (maskIndices width mask) copied)
    (envs : alloc.vec.Vec nbe.EnvNode) (frames : alloc.vec.Vec nbe.Frame)
    (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (enew : envs.val = self.s.envs.val ++ [nd])
    (fnew : frames.val = self.s.frames.val ++ [fr])
    (vnew : values.val = self.s.frame_values.val ++ copied)
    (index : target.val = self.s.envs.val.length)
    (findex : nd.frame.val = self.s.frames.val.length)
    (framed : nd.frame ≠ nbe.NONE) (len : nd.len.val = width) (bits : fr.mask.val = mask)
    (bound : mask < 2^width) (start : fr.start.val = self.s.frame_values.val.length)
    (subst : (Rd.ofEngine names self).SubstReads nd.subst σ.subst)
    (memo : nd.pruned = nbe.ROOT)
    (entries : ∀ hh f, TableHas ids hh f → TableHas self.s.frame_ids hh f ∨ f = target)
    (envBound : envs.val.length ≤ U32.max - 1) (ready : TableClearable ids)
    (usable : (G.handles.env env).Allows Δ) :
    let G' := G.withEnv target (captureOrigin G.handles copied)
    let en := {self with s := {self.s with envs, frames, frame_values := values, frame_ids := ids}}
    Inv W G' Δ names en ∧ EnvRep (Rd.ofEngine names en) target (σ.masked width mask) := by
  let R := Rd.ofEngine names self
  let R' := R.captureStore envs frames values ids
  let G' := G.withEnv target (captureOrigin G.handles copied)
  have absent : R.envAt target = none := by simp [R, Rd.envAt, index]
  have hi : Inv W G' Δ names self := h.reoriginEnv target _ absent
  have grow : StoreExtends R R' := captureAppend_extends R envs frames values ids
    (by intro i x hx; rw [enew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
    (by intro i x hx; rw [fnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
    (by intro i x hx; rw [vnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
  have raw : R'.envAt target = some ⟨nd.parent, nd.value, nd.len, nd.subst, nd.frame⟩ := by
    simp [R', Rd.captureStore, Rd.envAt, enew, index]
  have frame : R'.s.frames.val[nd.frame.val]? = some fr := by
    simp [R', Rd.captureStore, fnew, findex]
  have lookup : ∀ i v, copied[bitsBelow mask i]? = some v → frameValue R'.s fr i = some v := by
    intro i v hv
    exact frameValue_suffix vnew start bits hv
  have represented : EnvRep R' target (σ.masked width mask) :=
    masked_frame_rep source grow copy raw framed frame len bits bound (grow.subst subst) lookup
  have old : ∀ e node, envs.val[e.val]? = some node → e ≠ target → self.s.envs.val[e.val]? = some node := by
    intro e node hn ne
    have neq : e.val ≠ self.s.envs.val.length := fun eq => ne (UScalar.eq_of_val_eq (eq.trans index.symm))
    rw [enew] at hn
    by_cases lt : e.val < self.s.envs.val.length
    · simpa only [List.getElem?_append_left lt] using hn
    · have ge : self.s.envs.val.length ≤ e.val := by omega
      rw [List.getElem?_append_right ge] at hn
      have gt : 0 < e.val - self.s.envs.val.length := by omega
      simp [List.getElem?_singleton, Nat.ne_of_gt gt] at hn
  have atTarget : ∀ node, envs.val[target.val]? = some node → node = nd := by
    intro node hn
    simpa [enew, index] using hn.symm
  have copiedUsable : ∀ v ∈ copied, (G.handles.val v).Allows Δ := by
    intro v hv
    obtain ⟨i, _, _, _, hc⟩ := copied_mask_value copy hv
    exact hc.origin h.handles Δ usable
  have newOrigin : G'.handles.env target = captureOrigin G.handles copied := by simp [G', Ghost.withEnv]
  have capture : ∀ i v, fr.mask.val.testBit i → frameValue R'.s fr i = some v →
      (R'.slotVal v).isSome ∧ (G'.handles.val v).Refines (G'.handles.env target) := by
    intro i v bit hv
    rw [bits] at bit
    have lt : i < width := by
      by_contra ge
      have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega : width ≤ i)))
      simp [hz] at bit
    obtain ⟨w, a, hw, ha, hr⟩ := copied_mask_cell source copy lt bit
    cases hv.symm.trans (lookup i w hw)
    refine ⟨grow.isSome_val hr.isSome, ?_⟩
    rw [newOrigin]
    exact captureOrigin.member copiedUsable (List.mem_of_getElem? hw)
  have storage : FrameStorage R' := h.store.frameStorage.captureAppend envs frames values ids grow (by
    intro e node hn hf
    by_cases eq : e = target
    · subst e
      cases atTarget node hn
      refine Or.inr ⟨fr, frame, fun i bit => ?_⟩
      have lt : i < width := by
        by_contra ge
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega : width ≤ i)))
        simp [bits, hz] at bit
      obtain ⟨v, a, hv, _, _⟩ := copied_mask_cell source copy lt (bits ▸ bit)
      exact Option.isSome_iff_exists.mpr ⟨v, lookup i v hv⟩
    · exact Or.inl (old e node hn eq))
  have handles : HandlesOK W G'.handles R' := hi.handles.captureStore envs frames values ids grow (by
    intro e node hn
    by_cases eq : e = target
    · subst e
      cases atTarget node hn
      refine ⟨fun hf _ => (framed hf).elim, fun _ fr' hf i v hb hv => ?_⟩
      cases hf.symm.trans frame
      exact capture i v hb hv
    · have hn0 := old e node hn eq
      exact hi.handles.envAt_grow hi.store.frameStorage grow (e := e)
        (node := ⟨node.parent, node.value, node.len, node.subst, node.frame⟩) (by simp [R, Rd.envAt, hn0]))
  have caches : CacheOK W G' R' := hi.cache.captureStore envs frames values ids grow (by
    intro hh f hit
    rcases entries hh f hit with oldHit | rfl
    · obtain ⟨node, fr0, τ, hn, hf, hfr, hr, hv, ho⟩ := hi.cache.frameIds hh f oldHit
      refine ⟨node, fr0, τ, grow.envs _ _ hn, hf, grow.frames _ _ hfr, hr.mono grow, ?_, ?_⟩
      · intro i v hl hb hval
        obtain ⟨_, _, rfl, oldVal⟩ := hi.store.frameStorage.capture_back grow hn hf
          (grow.frames _ _ hfr) hb hval
        exact grow.isSome_val (hv i v hl hb oldVal)
      · intro δ hs
        exact ho δ (fun i v hl hb hval => hs i v hl hb (grow.frameValue hval))
    · refine ⟨_, fr, σ.masked width mask, raw, framed, frame, represented,
        fun i v _ hb hv => (capture i v hb hv).1, ?_⟩
      intro δ hs
      rw [newOrigin]
      apply captureOrigin.allows
      intro v hv
      obtain ⟨i, lt, bit, hv', _⟩ := copied_mask_value copy hv
      exact hs i v (len.symm ▸ lt) (bits.symm ▸ bit) (lookup i v hv')) (by
    intro e node hn hp
    by_cases eq : e = target
    · subst e; cases atTarget node hn; exact (hp memo).elim
    · obtain ⟨σ, τ, hs, ht, ha, hc, ho⟩ := hi.cache.pruned e node (old e node hn eq) hp
      exact ⟨σ, τ, hs.mono grow, ht.mono grow, ha, hc, ho⟩)
  have extended : ExtendedOK R' := by
    intro k e ht
    obtain ⟨parent, value, node, pn, hk, he, hp, hn, hv, hf, hl, hs⟩ := hi.store.extended k e ht
    exact ⟨parent, value, node, pn, hk, grow.envs _ _ he, grow.envs _ _ hp, hn, hv, hf, hl, hs⟩
  exact ⟨hi.captureStore envs frames values ids grow caches handles storage extended envBound ready, represented⟩

end Kernel.Proof.Nbe
