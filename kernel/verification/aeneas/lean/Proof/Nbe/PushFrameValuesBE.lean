import Proof.Nbe.PruneMaskBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Extending the scratch vector preserves every existing frame-value lookup. -/
theorem frameValue_append {s s' : nbe.Store} {fr i v extra}
    (he : s'.frame_values.val = s.frame_values.val ++ extra)
    (hv : frameValue s fr i = some v) : frameValue s' fr i = some v := by
  unfold frameValue at *
  rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]
  exact hv

/-- The frame copier appends the selected entries in increasing variable order. -/
theorem push_frame_values_loop_spec (fr : nbe.Frame) (value : Nat → nbe.V) :
    ∀ s bits out, nbe.Engine.push_frame_values_loop s fr bits = ok out →
      (∀ i ∈ maskIndices 64 bits.val, frameValue s fr i = some (value i)) →
      out = {s with frame_values := out.frame_values} ∧
        out.frame_values.val = s.frame_values.val ++ (maskIndices 64 bits.val).map value := by
  partial_induct nbe.Engine.push_frame_values_loop
  intro rec ih s bits out call values
  dsimp only at call
  split at call
  · rename_i hne
    have hpos : 0 < bits.val := by scalar_tac
    have hbound : bits.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax
    have hkeys := maskIndices_clear hbound hpos
    obtain ⟨i, htz, call⟩ := bind_eq_ok call
    have hitz : i.val = StdModel.trailingZeros 64 bits.val := by
      unfold core.num.U64.trailing_zeros at htz
      dsimp only at htz
      split at htz
      · cases Result.ok_injective htz
        simp only [U32.ofNatCore_val_eq, U64.numBits, UScalarTy.U64_numBits_eq]
      · simp at htz
    rw [← hitz] at hkeys
    have himem : i.val ∈ maskIndices 64 bits.val := by rw [hkeys]; exact .head _
    have hi64 : i.val < 64 := (List.mem_filter.mp himem).1 |> List.mem_range.mp
    obtain ⟨power, hpower, call⟩ := bind_eq_ok call
    have hp : power.val = 2 ^ i.val := by
      have hs := U64.ShiftLeft_spec 1#u64 i hi64
      rw [hpower, WP.spec_ok] at hs
      rw [hs.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
        show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi64)]
    obtain ⟨low, hlow, call⟩ := bind_eq_ok call
    have hlowval : low.val = 2 ^ i.val - 1 := by
      have hs := UScalar.sub_equiv power 1#u64
      rw [hlow] at hs
      have ht := hs.2.1
      have hone : (1#u64 : U64).val = 1 := rfl
      omega
    obtain ⟨below, hbelow, call⟩ := bind_eq_ok call
    simp only [lift] at hbelow
    cases Result.ok_injective hbelow
    obtain ⟨rank, hrank, call⟩ := bind_eq_ok call
    have hrankval : rank.val = bitsBelow fr.mask.val i.val := by
      unfold core.num.U64.count_ones at hrank
      dsimp only at hrank
      split at hrank
      · cases Result.ok_injective hrank
        simp only [U32.ofNatCore_val_eq]
        rw [UScalar.val_and, hlowval, countOnes_masked _ _ hi64]
      · simp at hrank
    obtain ⟨offset, hoffset, call⟩ := bind_eq_ok call
    have hoff : offset.val = fr.start.val + rank.val := by
      have hs := UScalar.add_equiv fr.start rank
      rw [hoffset] at hs
      exact hs.2.1
    obtain ⟨idx, hidx, call⟩ := bind_eq_ok call
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨v, hv, call⟩ := bind_eq_ok call
    have hv := vec_index hv
    rw [U32.cast_Usize_val_eq, hoff, hrankval] at hv
    have hvframe : frameValue s fr i.val = some v := hv
    have hsame : v = value i.val := Option.some.inj (hvframe.symm.trans (values _ himem))
    subst v
    obtain ⟨pushed, hpush, call⟩ := bind_eq_ok call
    have happ := vec_push hpush
    obtain ⟨before, hbefore, call⟩ := bind_eq_ok call
    have hbeforeval : before.val = bits.val - 1 := by
      have hs := UScalar.sub_equiv bits 1#u64
      rw [hbefore] at hs
      have ht := hs.2.1
      have hone : (1#u64 : U64).val = 1 := rfl
      omega
    obtain ⟨rest, hrest, call⟩ := bind_eq_ok call
    simp only [lift] at hrest
    cases Result.ok_injective hrest
    have htail : maskIndices 64 (bits &&& before).val = maskIndices 64 (bits.val &&& (bits.val-1)) := by
      simp only [UScalar.val_and, hbeforeval]
    obtain ⟨hshape, hvals⟩ := ih {s with frame_values := pushed} (bits &&& before) out call (by
      intro j hj
      apply frameValue_append (extra := [value i.val]) happ
      apply values j
      rw [hkeys]
      exact List.mem_cons_of_mem _ (htail ▸ hj))
    refine ⟨hshape, ?_⟩
    rw [hvals, happ, hkeys, List.map_cons, ← htail, List.append_assoc]
    rfl
  · have hz : bits.val = 0 := by scalar_tac
    cases Result.ok_injective call
    exact ⟨rfl, by simp [maskIndices, hz]⟩

end Kernel.Proof.Nbe
