import Proof.Nbe.MaskWidthBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The generated copier changes only scratch storage; success appends every selected source handle in order. -/
theorem push_values_spec {names : verified_arena.Arena env.NameKey} {self : nbe.Engine}
    {env : nbe.EnvId} {σ : CEnv} {mask : U64} {out}
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (call : nbe.Engine.push_values self env mask = ok out) :
    out.2 = {self with s := out.2.s} ∧ FrameValuesExtension self.s out.2.s ∧
      (out.1 = .Ok () → ∃ values,
        out.2.s.frame_values.val = self.s.frame_values.val ++ values ∧
          List.Forall₂ (EnvCell (Rd.ofEngine names self) env)
            (maskIndices 64 mask.val) values) := by
  unfold nbe.Engine.push_values at call
  obtain ⟨zeros, hzeros, call⟩ := bind_eq_ok call
  simp only [lift] at hzeros
  cases Result.ok_injective hzeros
  obtain ⟨width, hwidth, call⟩ := bind_eq_ok call
  have hw := U64.leading_zeros_width mask rfl
  have hwidthval : width.val = 64-(core.num.U64.leading_zeros mask).val := by
    have hs := UScalar.sub_equiv 64#u32 (core.num.U64.leading_zeros mask)
    rw [hwidth] at hs
    have h := hs.2.1
    change 64 = width.val + (core.num.U64.leading_zeros mask).val at h
    omega
  obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨node, hnode, call⟩ := bind_eq_ok call
  have hn := vec_index hnode
  rw [U32.cast_Usize_val_eq] at hn
  split at call
  · obtain ⟨err, herr, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, .refl _, by intro h; cases h⟩
  · rename_i hbound
    have raw : (Rd.ofEngine names self).envAt env =
        some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
      simp [Rd.envAt, hn]
    have hnlen : node.len.val = σ.cells.length := by
      cases he with
      | root hcore hf hl hs => rw [raw] at hcore; cases hcore; change node.len.val = 0; exact congrArg UScalar.val hl
      | cons hcore hf hl hs hv hp => rw [raw] at hcore; cases hcore; exact hl
      | frame hcore hf hfr hb hs hl hn hv hr => rw [raw] at hcore; cases hcore; exact hl.symm
    have hb : ∀ i ∈ maskIndices 64 mask.val, 0 ≤ i ∧ i-0 < σ.cells.length := by
      intro i hi
      have hbit := (List.mem_filter.mp hi).2
      have hiwidth : i < width.val := by
        by_contra hge
        have hp : 2^width.val ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hwidthval ▸ hw.2) hp)
        rw [hz] at hbit
        cases hbit
      have hwl : width.val ≤ node.len.val := by scalar_tac
      exact ⟨by omega, by omega⟩
    obtain ⟨idx', hidx', call⟩ := bind_eq_ok call
    simp only [lift] at hidx'
    cases Result.ok_injective hidx'
    obtain ⟨node', hnode', call⟩ := bind_eq_ok call
    have hn' := vec_index hnode'
    rw [U32.cast_Usize_val_eq, hn] at hn'
    cases hn'
    obtain ⟨scan, hscan, call⟩ := bind_eq_ok call
    have hs := pushValuesScan_spec names self env mask 64 self.s mask node 0#i32 env σ scan
      (by decide) (by decide) (.refl _) he hn hb hscan
    cases scan with
    | inr err =>
      cases Result.ok_injective call
      exact ⟨rfl, hs, by intro h; cases h⟩
    | inl en =>
      cases Result.ok_injective call
      obtain ⟨shape, ext, values, appended, pairs⟩ := hs
      exact ⟨shape, ext, fun _ => ⟨values, appended, by simpa using pairs⟩⟩

end Kernel.Proof.Nbe
