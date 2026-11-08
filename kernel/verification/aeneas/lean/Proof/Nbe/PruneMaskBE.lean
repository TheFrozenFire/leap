import Proof.Nbe.SameClosureBC

open Aeneas Aeneas.Std
namespace Kernel.Proof.Nbe

/-- Selected variable indices in increasing order within a bounded mask. -/
def maskIndices (width mask : Nat) : List Nat :=
  (List.range width).filter (mask.testBit ·)

/-- The rank used by frame lookup addresses the corresponding selected index. -/
theorem maskIndices_at {width mask i : Nat} (hi : i < width) (hb : mask.testBit i = true) :
    (maskIndices width mask)[bitsBelow mask i]? = some i := by
  induction width with
  | zero => omega
  | succ w ih =>
    by_cases hlt : i < w
    · have hrec := ih hlt
      have hindex := (List.getElem?_eq_some_iff.mp hrec).1
      simp only [maskIndices] at hrec hindex
      simp only [maskIndices, List.range_succ, List.filter_append]
      rw [List.getElem?_append_left hindex]
      exact hrec
    · have heq : i = w := by omega
      subst i
      simp [maskIndices, List.range_succ, List.filter_append, hb, bitsBelow]

/-- Splitting the low bit exposes the selected indices of the shifted mask. -/
theorem maskIndices_succ (width mask : Nat) :
    maskIndices (width + 1) mask =
      (if mask % 2 = 1 then [0] else []) ++ (maskIndices width (mask / 2)).map Nat.succ := by
  simp only [maskIndices, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have heq : ((List.range width).filter ((mask.testBit ·) ∘ Nat.succ)) =
      (List.range width).filter ((mask / 2).testBit ·) := by
    apply List.filter_congr
    intro i hi
    simp [Function.comp, Nat.testBit_succ]
  rw [heq]
  rcases Nat.mod_two_eq_zero_or_one mask with h | h <;> simp [Nat.testBit_zero, h]

/-- Iterating least-set-bit removal enumerates selected indices in increasing order. -/
theorem maskIndices_clear {width mask : Nat} (hb : mask < 2 ^ width) (hz : 0 < mask) :
    maskIndices width mask = StdModel.trailingZeros width mask ::
      maskIndices width (mask &&& (mask - 1)) := by
  induction width generalizing mask with
  | zero => simp at hb; omega
  | succ width ih =>
    have hq : mask / 2 < 2 ^ width := by rw [Nat.pow_succ] at hb; omega
    by_cases heven : mask % 2 = 0
    · have hqp : 0 < mask / 2 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = (mask / 2) &&& (mask / 2 - 1) := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 - 1 by omega]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, heven]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit,
        ite_eq_right (by omega), ite_eq_right (by omega), List.nil_append, List.nil_append,
        ih hq hqp, List.map_cons]
      simp [StdModel.trailingZeros, heven, Nat.add_comm]
    · have hodd : mask % 2 = 1 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = mask / 2 := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 by omega, Nat.and_self]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hm : (mask - 1) % 2 = 0 := by omega
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, hm]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit]
      simp [StdModel.trailingZeros, hodd]

/-- A set bit bounds the number of low zero bits. -/
theorem trailingZeros_le {width mask i : Nat} (hi : i < width)
    (hb : mask.testBit i = true) : StdModel.trailingZeros width mask ≤ i := by
  induction width generalizing mask i with
  | zero => omega
  | succ width ih =>
    by_cases heven : mask % 2 = 0
    · rw [StdModel.trailingZeros, ite_eq_left heven]
      cases i with
      | zero => simp [Nat.testBit_zero, heven] at hb
      | succ i =>
        have ih := ih (mask := mask / 2) (i := i) (by omega)
          (by simpa only [Nat.testBit_succ] using hb)
        omega
    · simp [StdModel.trailingZeros, heven]

/-- Removing the least set bit clears precisely that selected position. -/
theorem clear_low_bit_at {width mask : Nat} (hb : mask < 2 ^ width) (hp : 0 < mask) :
    (mask &&& (mask - 1)).testBit (StdModel.trailingZeros width mask) = false := by
  induction width generalizing mask with
  | zero => simp at hb; omega
  | succ width ih =>
    by_cases heven : mask % 2 = 0
    · have hq : mask / 2 < 2 ^ width := by rw [Nat.pow_succ] at hb; omega
      have hqp : 0 < mask / 2 := by omega
      rw [StdModel.trailingZeros, ite_eq_left heven, Nat.add_comm 1,
        Nat.testBit_succ, Nat.and_div_two, show (mask - 1) / 2 = mask / 2 - 1 by omega]
      exact ih hq hqp
    · have hodd : mask % 2 = 1 := by omega
      have hm : (mask - 1) % 2 = 0 := by omega
      have hz : (mask &&& (mask - 1)) % 2 = 0 := by
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, hm]
        omega
      simp [StdModel.trailingZeros, hodd, Nat.testBit_zero, hz]

/-- Complementing a machine mask flips each in-range bit. -/
theorem U64.testBit_not (mask : U64) {i : Nat} (hi : i < 64) :
    (~~~mask).val.testBit i = !mask.val.testBit i := by
  change (~~~mask.bv).toNat.testBit i = !mask.bv.toNat.testBit i
  rw [← BitVec.getElem_eq_testBit_toNat (~~~mask.bv) i hi,
    ← BitVec.getElem_eq_testBit_toNat mask.bv i hi]
  simp

/-- Clearing a machine mask's lowest selected bit agrees with the predecessor scan. -/
theorem U64.clear_at_low {mask power : U64} {i : Nat}
    (hp : power.val = 2 ^ i) (hi : i = StdModel.trailingZeros 64 mask.val)
    (hne : 0 < mask.val) :
    (mask &&& ~~~power).val = mask.val &&& (mask.val - 1) := by
  have hm : mask.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using mask.hmax
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [UScalar.val_and, Nat.testBit_and, U64.testBit_not power hj, hp,
      Nat.testBit_two_pow]
    by_cases heq : i = j
    · subst j
      simp [hi, clear_low_bit_at hm hne]
    · by_cases hbit : mask.val.testBit j = true
      · simp [heq, hbit, clear_low_bit hm j hbit (by omega)]
      · have hf : mask.val.testBit j = false := by simpa using hbit
        simp [Nat.testBit_and, heq, hf]
  · have hl : (mask &&& ~~~power).val < 2 ^ 64 := by
      simpa only [UScalarTy.U64_numBits_eq] using (mask &&& ~~~power).hmax
    have hr : mask.val &&& (mask.val - 1) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hm
    have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr hpow)]

/-- Splitting an index range splits its selected mask indices. -/
theorem maskIndices_add (a b mask : Nat) :
    maskIndices (a + b) mask = maskIndices a mask ++
      (maskIndices b (mask >>> a)).map (a + ·) := by
  simp only [maskIndices, List.range_add, List.filter_append, List.filter_map]
  congr 2
  apply List.filter_congr
  intro i hi
  simp [Nat.testBit_shiftRight]

/-- High zero bits do not add selected indices. -/
theorem maskIndices_truncate {a b mask : Nat} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → mask.testBit i = false) : maskIndices b mask = maskIndices a mask := by
  rw [show b = a + (b-a) by omega, maskIndices_add]
  have hempty : maskIndices (b-a) (mask >>> a) = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i hi
    simp [Nat.testBit_shiftRight, hz (a+i) (by omega)]
  simp [hempty]

/-- Advancing along an environment removes the common zero prefix of its mask. -/
theorem maskIndices_shift {width offset mask : Nat} (hoff : offset ≤ width)
    (hb : mask < 2 ^ width) (hlo : ∀ i ∈ maskIndices width mask, offset ≤ i) :
    maskIndices width mask = (maskIndices width (mask >>> offset)).map (offset + ·) := by
  have hlozero : maskIndices offset mask = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i hi hbit
    have hm : i ∈ maskIndices width mask := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbit⟩
    have he := hlo i hm
    omega
  have hhi : maskIndices width (mask >>> offset) = maskIndices (width-offset) (mask >>> offset) := by
    apply maskIndices_truncate (by omega)
    intro i hi
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  conv_lhs => rw [show width = offset + (width-offset) by omega, maskIndices_add]
  rw [hlozero, List.nil_append, hhi]

end Kernel.Proof.Nbe
