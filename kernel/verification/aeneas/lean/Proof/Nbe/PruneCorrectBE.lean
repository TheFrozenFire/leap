import Proof.Nbe.TableBE
import Proof.Nbe.FreshCaptureBE
import Proof.Nbe.ReusedCaptureBE
import Proof.Nbe.PruneReuseBE
import Proof.Nbe.PruneScratchBE
import Proof.Nbe.PruneFinishBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- An accepted frame-comparison checks exactly the copied suffix at every packed position. -/
theorem slice_copied_lookup {values : List nbe.V} {copied : List nbe.V} {start count : Nat}
    (same : values.slice start (start+count) = copied) {j v}
    (hv : copied[j]? = some v) : values[start+j]? = some v := by
  rw [← same] at hv
  have lt : j < (values.slice start (start+count)).length := (List.getElem?_eq_some_iff.mp hv).1
  rw [List.slice_length] at lt
  simp only [List.slice, List.getElem?_take, List.getElem?_drop] at hv
  split at hv
  · exact hv
  · cases hv

/-- Pruning returns the exact selected source cells and preserves the evaluator invariant. -/
theorem prune_correct {W G Δ names self env σ mask out}
    (hi : Inv W G Δ names self) (source : EnvRep (Rd.ofEngine names self) env σ)
    (usable : (G.handles.env env).Allows Δ)
    (call : nbe.Engine.prune self env mask = ok out) :
    EnginePost W names G Δ self out (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ τ.subst = σ.subst ∧
        (∀ i, τ.cell i = if mask.val.testBit i then σ.cell i else none) ∧
          (G'.handles.env key).Refines (G.handles.env env)) := by
  unfold nbe.Engine.prune at call
  obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨node, hn, call⟩ := bind_eq_ok call
  have raw := vec_index hn
  rw [U32.cast_Usize_val_eq] at raw
  have sourceCore : (Rd.ofEngine names self).envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
    simp [Rd.envAt, raw]
  obtain ⟨⟨result, en⟩, pushed, call⟩ := bind_eq_ok call
  obtain ⟨shape, extension, copying⟩ := push_values_spec source pushed
  cases result with
  | Err error =>
    obtain ⟨values, truncated, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rw [frameValues_rollback shape extension truncated]
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun key hk => by cases hk⟩
  | Ok success =>
    obtain ⟨copied, appended, copy⟩ := copying rfl
    let values := en.s.frame_values
    have engine : en = {self with s := {self.s with frame_values := values}} := by
      calc en = {self with s := en.s} := shape
           _ = _ := by rw [extension.shape]
    rw [engine] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨h, _, call⟩ := bind_eq_ok call
    obtain ⟨hash, shifted, call⟩ := bind_eq_ok call
    obtain ⟨count, counted, call⟩ := bind_eq_ok call
    obtain ⟨candidate, hit, call⟩ := bind_eq_ok call
    obtain ⟨existing, filtered, call⟩ := bind_eq_ok call
    cases existing with
    | some target =>
      obtain ⟨rolled, truncated, call⟩ := bind_eq_ok call
      obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
      simp only [lift] at hidx
      cases Result.ok_injective hidx
      obtain ⟨⟨oldNode, back⟩, indexed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      have filterFacts : candidate = some target ∧
          nbe.Engine.prune.closure.Insts.CoreOpsFunctionFnOnceTupleShared8EnvIdBool.call_once
            (self.s.envs, self.s.frames, values, node.subst, mask, count, alloc.vec.Vec.len self.s.frame_values) target = ok true := by
        cases candidate <;> simp only [core.option.Option.filter] at filtered
        · have contra := Result.ok_injective filtered; cases contra
        · rename_i f
          obtain ⟨b, hb, filtered⟩ := bind_eq_ok filtered
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at filtered
          · have contra := Result.ok_injective filtered; cases contra
          · cases Result.ok_injective filtered
            exact ⟨rfl, hb⟩
      have hashNotEmpty : hash ≠ table.EMPTY := by
        have hs := U64.ShiftRight_IScalar_spec h 1#i32 (by decide) (by decide)
        rw [shifted, WP.spec_ok] at hs
        have hv : hash.val = h.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using hs.1
        have hb : h.val < 18446744073709551616 := h.hmax
        have lt : hash.val < 9223372036854775808 := by omega
        intro he
        have eq := congrArg UScalar.val he
        norm_num [table.EMPTY, core.num.U64.MAX, U64.rMax] at eq
        omega
      obtain ⟨oldCore, fr, τ, oldRaw, framed, frame, targetRead, occupied, allows⟩ :=
        hi.cache.frameIds hash target (table_get_has hashNotEmpty (filterFacts.1 ▸ hit))
      obtain ⟨nd, fr', hnd, hfr, sameSubst, sameMask, sameSlice⟩ := prune_reuse_matches filterFacts.2
      have targetCore : (Rd.ofEngine names self).envAt target = some ⟨nd.parent, nd.value, nd.len, nd.subst, nd.frame⟩ := by simp [Rd.envAt, hnd]
      cases oldRaw.symm.trans targetCore
      cases frame.symm.trans hfr
      have assignment : τ.subst = σ.subst := by
        have ha := targetRead.assignment targetCore
        rw [sameSubst] at ha
        exact (Rd.SubstReads.functional ha (source.assignment (node := ⟨node.parent, node.value, node.len, node.subst, node.frame⟩) sourceCore))
      cases τ with | mk f cells =>
        change f = σ.subst at assignment
        subst f
        have look : ∀ i v, copied[bitsBelow mask.val i]? = some v → frameValue self.s fr i = some v := by
          intro i v hv
          have copiedSlice : values.val.slice fr.start.val (fr.start.val + count.val) = copied := by
            simpa [alloc.vec.Vec.len_val, values, appended] using sameSlice
          have hs := slice_copied_lookup copiedSlice hv
          have grown : frameValue {self.s with frame_values := values} fr i = some v := by
            simpa only [frameValue, sameMask] using hs
          obtain ⟨j, hj, hc⟩ := forall₂_lookup copy.flip hv
          have rank := maskIndices_rank hj
          have bit := (List.mem_filter.mp (List.mem_of_getElem? hj)).2
          have grown' : frameValue {self.s with frame_values := values} fr j = some v := by
            simpa only [frameValue, sameMask, rank] using grown
          have old := hi.store.frameStorage.frameValue_back hnd framed frame
            (sameMask.symm ▸ bit) extension.values grown'
          simpa only [frameValue, sameMask, rank] using old
        have facts := reused_capture hi source copy targetCore framed frame targetRead
          (congrArg UScalar.val sameMask) (by simpa using mask.hmax) look allows
        have restored : rolled = self.s.frame_values := by
          have er := frameValues_rollback shape extension truncated
          exact congrArg (fun en => en.s.frame_values) er
        rw [restored] at *
        exact prune_finish hi (.refl _) (.refl _ _) source targetRead rfl facts.1 facts.2 indexed
    | none =>
      obtain ⟨target, ht, call⟩ := bind_eq_ok call
      obtain ⟨zeros, hz, call⟩ := bind_eq_ok call
      simp only [lift] at hz
      cases Result.ok_injective hz
      obtain ⟨width, hw, call⟩ := bind_eq_ok call
      obtain ⟨frameId, hf, call⟩ := bind_eq_ok call
      obtain ⟨envs, he, call⟩ := bind_eq_ok call
      obtain ⟨start, hs, call⟩ := bind_eq_ok call
      obtain ⟨frames, hfr, call⟩ := bind_eq_ok call
      obtain ⟨⟨probe, ids⟩, hp, call⟩ := bind_eq_ok call
      have widthval : width.val = 64-(core.num.U64.leading_zeros mask).val := by
        have spec := UScalar.sub_equiv 64#u32 (core.num.U64.leading_zeros mask)
        rw [hw] at spec
        have eq := spec.2.1
        change 64 = width.val + (core.num.U64.leading_zeros mask).val at eq
        omega
      have bound : mask.val < 2^width.val := widthval ▸ (U64.leading_zeros_width mask rfl).2
      have shortened : maskIndices width.val mask.val = maskIndices 64 mask.val := by
        exact (maskIndices_truncate (by have hz := (U64.leading_zeros_width mask rfl).1; omega : width.val ≤ 64)
          (fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) hi)))).symm
      have enew := vec_push he
      have fnew := vec_push hfr
      have eindex := id_val ht
      have findex := id_val hf
      have startval := id_val hs
      have fne : frameId ≠ nbe.NONE := by
        intro eq
        have hb := id_lt_stuck hf
        rw [eq] at hb
        have noneval : nbe.NONE.val = 4294967295 := by unfold nbe.NONE; rfl
        rw [noneval, U32.max_eq] at hb
        omega
      let G' := G.withEnv target (captureOrigin G.handles copied)
      let finish := fun (ids' : table.Table nbe.EnvId)
          (entries : ∀ hh f, TableHas ids' hh f → TableHas self.s.frame_ids hh f ∨ f = target)
          (ready : TableClearable ids') =>
        hi.freshCapture source (shortened ▸ copy) envs frames values ids'
          enew fnew appended eindex findex fne rfl rfl bound startval
          (source.assignment sourceCore) rfl entries
          (by rw [enew, List.length_append, List.length_singleton]; change self.s.envs.val.length + 1 ≤ U32.max - 1; have hb := id_lt_stuck ht; have eix : target.val = self.s.envs.val.length := eindex; omega) ready usable
      have ghost : GhostExtends G G' (Rd.ofEngine names self) := by
        refine ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
        intro e core he
        have ne : e ≠ target := by
          intro eq
          subst e
          simp [Rd.envAt, eindex, alloc.vec.Vec.len_val] at he
        simp [G', Ghost.withEnv, Function.update_of_ne ne]
      have origin : (G'.handles.env target).Refines (G.handles.env env) := by
        simp only [G', Ghost.withEnv, Function.update_self]
        apply captureOrigin.refines
        intro v hv
        obtain ⟨i, _, _, _, hc⟩ := copied_mask_value copy hv
        exact hc.origin hi.handles
      have growth (ids' : table.Table nbe.EnvId) := captureAppend_extends (Rd.ofEngine names self)
        envs frames values ids'
        (by intro i x hx; rw [enew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
        (by intro i x hx; rw [fnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
        (by intro i x hx; rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
      cases probe with
      | Found old =>
        obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
        simp only [lift] at hidx
        cases Result.ok_injective hidx
        obtain ⟨⟨oldNode, back⟩, indexed, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨hinv, hread⟩ := finish ids (fun hh f ht => Or.inl ((probe_has hp).1 hh f ht)) (hi.clearable.frameIds.probe hp)
        exact prune_finish hinv (growth _).issued ghost source hread rfl
          (σ.masked_cell_of_bound bound) origin indexed
      | Vacant slot =>
        obtain ⟨ids', inserted, call⟩ := bind_eq_ok call
        obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
        simp only [lift] at hidx
        cases Result.ok_injective hidx
        obtain ⟨⟨oldNode, back⟩, indexed, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have entries : ∀ hh f, TableHas ids' hh f → TableHas self.s.frame_ids hh f ∨ f = target := by
          intro hh f ht
          rcases insert_at_has inserted ht with ⟨rfl, rfl⟩ | ht
          · exact Or.inr rfl
          · exact Or.inl ((probe_has hp).1 hh f ht)
        obtain ⟨hinv, hread⟩ := finish ids' entries (TableClearable.insert_at inserted)
        exact prune_finish hinv (growth _).issued ghost source hread rfl
          (σ.masked_cell_of_bound bound) origin indexed

end Kernel.Proof.Nbe
