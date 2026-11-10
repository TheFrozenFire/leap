import Proof.Nbe.PushFrameValuesBE
import Proof.Nbe.EnvironmentCellBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Scratch copying changes only the frame-value vector and preserves its occupied prefix. -/
structure FrameValuesExtension (before after : nbe.Store) : Prop where
  shape : after = {before with frame_values := after.frame_values}
  values : ∀ (i : Nat) (v : nbe.V), before.frame_values.val[i]? = some v → after.frame_values.val[i]? = some v

theorem FrameValuesExtension.refl (s : nbe.Store) : FrameValuesExtension s s :=
  ⟨rfl, fun _ _ h => h⟩

theorem FrameValuesExtension.trans {s s' s'' : nbe.Store}
    (h : FrameValuesExtension s s') (h' : FrameValuesExtension s' s'') :
    FrameValuesExtension s s'' := by
  refine ⟨?_, fun i v hi => h'.values i v (h.values i v hi)⟩
  rw [h'.shape, h.shape]

theorem FrameValuesExtension.append {s : nbe.Store} {values : alloc.vec.Vec nbe.V}
    {extra : List nbe.V} (h : values.val = s.frame_values.val ++ extra) :
    FrameValuesExtension s {s with frame_values := values} :=
  ⟨rfl, fun i v hi => by
    change values.val[i]? = some v
    rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi⟩

theorem FrameValuesExtension.frameValue {s s' fr i v}
    (h : FrameValuesExtension s s') (hv : frameValue s fr i = some v) :
    frameValue s' fr i = some v := h.values _ _ hv

/-- A zero masked difference says that every selected machine bit belongs to the target mask. -/
theorem U64.subset_of_and_not_zero {bits mask : U64} (h : bits &&& ~~~mask = 0#u64)
    {i : Nat} (hb : bits.val.testBit i = true) : mask.val.testBit i = true := by
  have hi : i < 64 := by
    by_contra hn
    have hmax : bits.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax
    have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmax hpow)
    rw [hz] at hb
    cases hb
  have he := congrArg (fun x : U64 => x.val.testBit i) h
  rw [UScalar.val_and, Nat.testBit_and, U64.testBit_not _ hi, hb] at he
  simpa using he

/-- Every selected bit of a represented frame has an occupied concrete frame-value entry. -/
theorem EnvRep.frame_occupied {R env σ node fr i}
    (he : EnvRep R env σ) (hn : R.s.envs.val[env.val]? = some node)
    (hf : node.frame ≠ nbe.NONE) (hfr : R.s.frames.val[node.frame.val]? = some fr)
    (hb : i < σ.cells.length) (hm : fr.mask.val.testBit i = true) :
    ∃ v, frameValue R.s fr i = some v := by
  have raw : R.envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
    simp [Rd.envAt, hn]
  cases he with
  | root he hframe hlen hs =>
    rw [raw] at he
    cases he
    exact (hf hframe).elim
  | cons he hframe hlen hs ha hp =>
    rw [raw] at he
    cases he
    exact (hf hframe).elim
  | @frame _ _ fr' f cells he hframe hfr' hbound hs hlen hn hv hr =>
    rw [raw] at he
    cases he
    cases hfr.symm.trans hfr'
    cases hcell : cells[i]? with
    | none => simp at hcell; simp only [CEnv.cells] at hb; omega
    | some value =>
      cases value with
      | none => have hfalse := (hn i hb).mp hcell; simp [hm] at hfalse
      | some a => exact Option.isSome_iff_exists.mp (hv i a hcell)

/-- The generated frame copier preserves the engine and appends its selected concrete values. -/
theorem push_frame_values_spec {self fr bits en} (value : Nat → nbe.V)
    (call : nbe.Engine.push_frame_values self fr bits = ok en)
    (values : ∀ i ∈ maskIndices 64 bits.val, frameValue self.s fr i = some (value i)) :
    en = {self with s := en.s} ∧ FrameValuesExtension self.s en.s ∧
      en.s.frame_values.val = self.s.frame_values.val ++ (maskIndices 64 bits.val).map value := by
  unfold nbe.Engine.push_frame_values at call
  obtain ⟨store, hstore, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨shape, appended⟩ := push_frame_values_loop_spec fr value self.s bits store hstore values
  exact ⟨rfl, ⟨shape, fun i v hi => by
    rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi⟩, appended⟩

end Kernel.Proof.Nbe
