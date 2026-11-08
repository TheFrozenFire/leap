import Proof.Nbe.ReductionNativeOps

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
open num_bigint.biguint.BigUint

namespace Kernel.Proof.Shift
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The lower word of a two-word right shift by one bit. -/
def halfWord (a : U32) (next : Option U32) : U32 :=
  U32.ofNatCore (a.val / 2 + (next.map UScalar.val |>.getD 0) % 2 * 2147483648) (by
    have ha := a.hmax
    have hm := Nat.mod_lt ((next.map UScalar.val).getD 0) (by decide : 0 < 2)
    simp only [UScalarTy.U32_numBits_eq] at *
    omega)

/-- A one-bit shift of little-endian words, retaining the allocated length. -/
def halfWords : List U32 → List U32
  | [] => []
  | a :: rest => halfWord a rest.head? :: halfWords rest

/-- A returning slice update replaces exactly its indexed word. -/
theorem slice_update_words {s : Slice U32} {i : Usize} {x out}
    (h : Slice.update s i x = ok out) : out.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp only [Slice.from_val]

/-- The one-bit loop preserves its processed prefix and shifts the remaining suffix. -/
theorem shift_one_loop_words : ∀ (s : Slice U32) i out,
    verified_shift.shift_one_loop s i = ok out →
    out.val = s.val.take i.val ++ halfWords (s.val.drop i.val) := by
  partial_induct verified_shift.shift_one_loop
  intro recurse ih s i out hc
  dsimp only at hc
  split at hc
  · rename_i hbound
    have hb : i.val < s.val.length := by scalar_tac
    obtain ⟨a, ha, hc⟩ := bind_eq_ok hc
    have ha : s.val[i.val]? = some a := by
      have hs := Slice.index_usize_spec s i hb
      rw [ha] at hs
      simp only [WP.spec_ok] at hs
      exact List.getElem?_eq_some_iff.mpr ⟨hb, hs.symm⟩
    obtain ⟨low, hlow, hc⟩ := bind_eq_ok hc
    obtain ⟨nextIdx, hnext, hc⟩ := bind_eq_ok hc
    have hnextval : nextIdx.val = i.val + 1 := by
      have h := UScalar.add_equiv i 1#usize
      rw [hnext] at h
      exact h.2.1
    obtain ⟨carry, hcarry, hc⟩ := bind_eq_ok hc
    obtain ⟨word, hword, hc⟩ := bind_eq_ok hc
    obtain ⟨s', hs', hc⟩ := bind_eq_ok hc
    have hlowval : low.val = a.val / 2 := by
      obtain ⟨r, hr, hv⟩ := UScalar.div_spec a (y := 2#u32) (by decide)
      rw [hlow] at hr
      cases Result.ok_injective hr
      exact hv
    have hcarryval : carry.val = (s.val[i.val + 1]?.map UScalar.val |>.getD 0) % 2 * 2147483648 := by
      split at hcarry
      · rename_i hnbound
        have hnb : nextIdx.val < s.val.length := by scalar_tac
        obtain ⟨b, hb', hcarry⟩ := bind_eq_ok hcarry
        have hget : s.val[nextIdx.val]? = some b := by
          have hs := Slice.index_usize_spec s nextIdx hnb
          rw [hb'] at hs
          simp only [WP.spec_ok] at hs
          exact List.getElem?_eq_some_iff.mpr ⟨hnb, hs.symm⟩
        obtain ⟨r, hr, hcarry⟩ := bind_eq_ok hcarry
        have hrval : r.val = b.val % 2 := by
          have h := UScalar.rem_spec b (y := 2#u32) (by decide)
          rw [hr] at h
          simpa only [WP.spec_ok, show (2#u32 : U32).val = 2 from rfl] using h
        rw [← hnextval, hget]
        split at hcarry <;> cases Result.ok_injective hcarry
        · have : b.val % 2 = 1 := by scalar_tac
          simp [this]
        · have : b.val % 2 = 0 := by scalar_tac
          simp [this]
      · have hnb : s.val.length ≤ nextIdx.val := by scalar_tac
        cases Result.ok_injective hcarry
        rw [← hnextval, List.getElem?_eq_none_iff.mpr hnb]
        rfl
    have hwordval : word.val = (halfWord a (s.val[i.val + 1]?)).val := by
      have hadd : word.val = low.val + carry.val := by
        have h := UScalar.add_equiv low carry
        rw [hword] at h
        exact h.2.1
      simp only [hadd, hlowval, hcarryval, halfWord, U32.ofNatCore_val_eq]
    have hwordeq : word = halfWord a (s.val[i.val + 1]?) := UScalar.eq_of_val_eq hwordval
    have hsval := slice_update_words hs'
    rw [ih _ _ _ hc, hsval, hnextval]
    rw [List.take_succ_eq_append_getElem (by simpa [hsval] using hb)]
    have ht : (s.val.take i.val).set i.val word = s.val.take i.val :=
      List.set_eq_of_length_le (by simp)
    simp only [List.take_set, ht, List.getElem_set_self,
      List.drop_set, Nat.lt_succ_self, ite_true]
    rw [List.drop_eq_getElem_cons hb]
    rw [(List.getElem?_eq_some_iff.mp ha).2]
    simp only [halfWords]
    have hhead : (s.val.drop (i.val + 1)).head? = s.val[i.val + 1]? := by simp [List.head?_drop]
    rw [hhead, hwordeq, List.append_assoc]
    rfl
  · have hb : s.val.length ≤ i.val := by scalar_tac
    cases Result.ok_injective hc
    simp [List.take_of_length_le hb, List.drop_eq_nil_of_le hb, halfWords]


/-- The least significant word determines the low bit. -/
theorem digitsValue_mod_two (ds : List U32) :
    digitsValue ds % 2 = ((ds.head?.map UScalar.val).getD 0) % 2 := by
  cases ds <;> simp [digitsValue_cons, Nat.add_mod, Nat.mul_mod]

/-- Shifting each word with its neighbor's carry halves the represented natural. -/
theorem halfWords_value (ds : List U32) : digitsValue (halfWords ds) = digitsValue ds / 2 := by
  induction ds with
  | nil => rfl
  | cons a rest ih =>
    simp only [halfWords, digitsValue_cons, halfWord, U32.ofNatCore_val_eq, ih]
    rw [← digitsValue_mod_two rest]
    omega

/-- Every fixed-size word list denotes a number below its base power. -/
theorem digitsValue_lt (ds : List U32) : digitsValue ds < 4294967296 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons a rest ih =>
    have ha := a.hmax
    simp only [UScalarTy.U32_numBits_eq] at ha
    simp only [digitsValue_cons, List.length_cons, Nat.pow_succ]
    omega

/-- Removing low words divides the represented number by the corresponding base power. -/
theorem digitsValue_drop (ds : List U32) (n : Nat) :
    digitsValue (ds.drop n) = digitsValue ds / 4294967296 ^ n := by
  induction n generalizing ds with
  | zero => simp
  | succ n ih =>
    cases ds with
    | nil => simp
    | cons a rest =>
      have ha : a.val < 4294967296 := a.hmax
      have hdiv : (a.val + 4294967296 * digitsValue rest) / 4294967296 = digitsValue rest := by omega
      simp only [List.drop_succ_cons, digitsValue_cons]
      rw [ih, Nat.pow_succ, Nat.mul_comm (4294967296 ^ n), ← Nat.div_div_eq_div_mul, hdiv]

/-- The generated one-bit shift has the exact mathematical reading. -/
theorem shift_one_value {s out} (h : verified_shift.shift_one s = ok out) :
    digitsValue out.val = digitsValue s.val / 2 := by
  have hw := shift_one_loop_words s 0#usize out h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.drop_zero, List.nil_append] at hw
  rw [hw, halfWords_value]

/-- Repeated one-bit shifts divide by the remaining power of two. -/
theorem shift_bits_loop_value (bits : U32) : ∀ s count out,
    verified_shift.shift_bits_loop s bits count = ok out →
    count.val ≤ bits.val → digitsValue out.val = digitsValue s.val / 2 ^ (bits.val - count.val) := by
  partial_induct verified_shift.shift_bits_loop
  intro recurse ih s count out hc hle
  dsimp only at hc
  split at hc
  · rename_i hlt
    have hlt : count.val < bits.val := by scalar_tac
    obtain ⟨s1, hs1, hc⟩ := bind_eq_ok hc
    obtain ⟨count1, hcount, hc⟩ := bind_eq_ok hc
    have hv : count1.val = count.val + 1 := by
      have h := UScalar.add_equiv count 1#u32
      rw [hcount] at h
      exact h.2.1
    rw [ih _ _ _ hc (by omega), shift_one_value hs1, Nat.div_div_eq_div_mul]
    congr 2
    have he : bits.val - count.val = (bits.val - count1.val) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.mul_comm]
  · have hge : bits.val ≤ count.val := by scalar_tac
    cases Result.ok_injective hc
    simp [show bits.val - count.val = 0 by omega]

/-- A fixed number of bit shifts divides by that power of two. -/
theorem shift_bits_value {s bits out} (h : verified_shift.shift_bits s bits = ok out) :
    digitsValue out.val = digitsValue s.val / 2 ^ bits.val := by
  simpa using shift_bits_loop_value bits s 0#u32 out h (Nat.zero_le _)


/-- Converting a shift count either preserves it or proves it exceeds the machine index range. -/
theorem as_usize_value {value out} (hc : verified_shift.as_usize value = ok out) :
    match out with
    | some u => u.val = value.val
    | none => Usize.max < value.val := by
  unfold verified_shift.as_usize at hc
  obtain ⟨o, ho, hc⟩ := bind_eq_ok hc
  have hopen : UScalar.tryMkOpt .U64 value.val = o := Result.ok_injective ho
  have hbounds := UScalar.tryMkOpt_eq .U64 value.val
  rw [hopen] at hbounds
  have hsize : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with h | h <;> simp_all [U32.max_eq, U64.max_eq]
  have hmax : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
    rw [UScalar.cast_val_eq]
    have hv : core.num.Usize.MAX.val = Usize.max := by scalar_tac
    rw [hv, Nat.mod_eq_of_lt]
    simpa only [UScalarTy.U64_numBits_eq] using hsize
  cases o with
  | none =>
    cases Result.ok_injective hc
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at hbounds
    omega
  | some u =>
    simp only [lift, bind_ok] at hc
    split at hc
    · rename_i hgt
      cases Result.ok_injective hc
      have hgt : (UScalar.cast .U64 core.num.Usize.MAX).val < u.val := by scalar_tac
      rw [hmax] at hgt
      omega
    · rename_i hle
      cases Result.ok_injective hc
      have hle : u.val ≤ Usize.max := by scalar_tac
      have hv := UScalar.cast_inBounds_spec .Usize u (by simpa only [UScalar.max_USize_eq] using hle)
      simp only [lift, WP.spec_ok] at hv
      exact hv.trans hbounds.1

/-- The low five bits of the first word are the remainder modulo 32. -/
theorem digitsValue_mod_32 (ds : List U32) :
    digitsValue ds % 32 = ((ds.head?.map UScalar.val).getD 0) % 32 := by
  cases ds <;> simp [digitsValue_cons, Nat.add_mod, Nat.mul_mod]


/-- Whole-word division followed by the low-bit division is the requested shift. -/
theorem word_bit_division (a n : Nat) :
    a / 4294967296 ^ (n / 32) / 2 ^ (n % 32) = a / 2 ^ n := by
  rw [Nat.div_div_eq_div_mul]
  congr 1
  calc
    4294967296 ^ (n / 32) * 2 ^ (n % 32) = 2 ^ (32 * (n / 32)) * 2 ^ (n % 32) := by rw [Nat.pow_mul]
    _ = 2 ^ n := by rw [← Nat.pow_add, Nat.div_add_mod]

/-- A count that removes every allocated word gives zero. -/
theorem beyond_words (ds : List U32) (n : Nat) (h : ds.length ≤ n / 32) :
    digitsValue ds / 2 ^ n = 0 := by
  have hw : ds.drop (n / 32) = [] := List.drop_eq_nil_of_le h
  have hz := digitsValue_drop ds (n / 32)
  rw [hw] at hz
  rw [← word_bit_division, ← hz]
  simp

/-- The generated right shift divides by the requested arbitrary-size power of two. -/
theorem shift_right_value {value count out} (hc : verified_shift.shift_right value count = ok out) :
    out.val = value.val / 2 ^ count.val := by
  unfold verified_shift.shift_right at hc
  obtain ⟨o, ho, hc⟩ := bind_eq_ok hc
  obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
  split at hc
  · rename_i hbtrue
    have hz : count.val = 0 := by
      cases o with
      | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb; subst b; contradiction
      | some u =>
        have hu : u = 0#u64 := by
          simpa [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64, hbtrue] using hb.symm
        subst u
        exact (Insts.Num_traitsCastToPrimitive.to_u64_value count _ ho).symm
    cases Result.ok_injective hc
    simp [hz]
  · obtain ⟨q, hq, hc⟩ := bind_eq_ok hc
    obtain ⟨empty, hempty, hc⟩ := bind_eq_ok hc
    obtain ⟨bits, hbits, hc⟩ := bind_eq_ok hc
    have hbitsval : bits.val = count.val % 32 := by
      have hqval := (to_u32_digits_value count q hq).2
      rw [← hqval, digitsValue_mod_32]
      have hempty : empty = q.val.isEmpty := (Result.ok_injective hempty).symm
      subst empty
      split at hbits
      · have hn : q.val = [] := List.isEmpty_iff.mp (by assumption)
        cases Result.ok_injective hbits
        simp [hn]
      · rename_i hnonempty
        obtain ⟨a, ha, hbits⟩ := bind_eq_ok hbits
        have hb : 0 < q.val.length := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hnonempty))
        have ha' : q.val[0]? = some a := by
          change Slice.index_usize q.slice 0#usize = ok a at ha
          have hs := Slice.index_usize_spec q.slice 0#usize hb
          rw [ha] at hs
          simp only [WP.spec_ok] at hs
          exact List.getElem?_eq_some_iff.mpr ⟨hb, hs.symm⟩
        have hm := UScalar.rem_spec a (y := 32#u32) (by decide)
        rw [hbits] at hm
        simp only [WP.spec_ok] at hm
        simpa [List.head?_eq_getElem?, ha'] using hm
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hc
    obtain ⟨qs, hqs, hc⟩ := bind_eq_ok hc
    obtain ⟨quotient, hquotient, hc⟩ := bind_eq_ok hc
    have hquotientval : quotient.val = count.val / 32 := by
      have hs := shift_bits_value hqs
      have hv := (to_u32_digits_value count q hq).2
      have hn := Result.ok_injective hquotient
      cases hn
      simpa only [show (5#u32 : U32).val = 5 from rfl, alloc.vec.Vec.val] using hs.trans (congrArg (· / 32) hv)
    obtain ⟨ds, hds, hc⟩ := bind_eq_ok hc
    obtain ⟨words, hwords, hc⟩ := bind_eq_ok hc
    have hdsval := (to_u32_digits_value value ds hds).2
    have hw := as_usize_value hwords
    cases words with
    | none =>
      cases Result.ok_injective hc
      change 0 = value.val / 2 ^ count.val
      rw [← hdsval, beyond_words ds count.val (by have := ds.property; rw [hquotientval] at hw; omega)]
    | some words =>
      simp only at hc
      rw [hquotientval] at hw
      split at hc
      · have hlen : ds.val.length ≤ words.val := by scalar_tac
        cases Result.ok_injective hc
        change 0 = value.val / 2 ^ count.val
        rw [← hdsval, beyond_words ds count.val (by omega)]
      · obtain ⟨⟨suffix, pref⟩, hsplit, hc⟩ := bind_eq_ok hc
        have hsuffix : suffix.val = ds.val.drop words.val := by
          unfold alloc.vec.Vec.split_off at hsplit
          split at hsplit
          · cases Result.ok_injective hsplit; simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
          · simp at hsplit
        obtain ⟨s, hs, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        have hshift := shift_bits_value hs
        change digitsValue s.val = _
        rw [hshift]
        change digitsValue suffix.val / 2 ^ bits.val = _
        rw [hsuffix, digitsValue_drop, hbitsval, hw, word_bit_division, hdsval]

end Kernel.Proof.Shift

namespace Kernel.Proof.Nbe

/-- The generated arbitrary-size shift has its exact natural-number meaning. -/
theorem NeedsBR.shiftRight_spec : NeedsBR.ShiftRightSpec := by
  intro a b r hc
  rw [Nat.shiftRight_eq_div_pow]
  exact Shift.shift_right_value hc

end Kernel.Proof.Nbe
