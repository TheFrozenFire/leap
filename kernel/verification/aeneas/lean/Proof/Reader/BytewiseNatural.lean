import Proof.Reader.SwarNatural

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- A source byte accepted by wrapping subtraction is exactly an ASCII decimal digit. -/
theorem bytewise_digit {byte : U8}
    (hd : ¬ core.num.U8.wrapping_sub byte 48#u8 > 9#u8) :
    48 ≤ byte.val ∧ byte.val ≤ 57 ∧
      (core.num.U8.wrapping_sub byte 48#u8).val = byte.val - 48 := by
  have hb := byte.hmax
  have hd' : (core.num.U8.wrapping_sub byte 48#u8).val ≤ 9 := by scalar_tac
  change (byte.bv - 48#8).toNat ≤ 9 at hd'
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hd'
  change byte.val < 256 at hb
  norm_num at hd'
  have hval : (core.num.U8.wrapping_sub byte 48#u8).val = (208 + byte.val) % 256 := rfl
  omega

/-- The consumed byte prefix has an exact modular decimal accumulator and contains only ASCII digits. -/
def BytewisePrefix (bytes : List U8) (n : U64) (len : Usize) : Prop :=
  len.val ≤ bytes.length ∧ n.bv = BitVec.ofNat 64 (decimalBytes (bytes.take len.val)) ∧
    ∀ byte ∈ bytes.take len.val, 48 ≤ byte.val ∧ byte.val ≤ 57

/-- One accepted byte extends the positional prefix accumulator, including a possible twentieth digit. -/
theorem bytewise_prefix_step {bytes : List U8} {n : U64} {len next : Usize} {byte : U8}
    (hp : BytewisePrefix bytes n len) (hg : bytes[len.val]? = some byte)
    (hd : ¬ core.num.U8.wrapping_sub byte 48#u8 > 9#u8)
    (ha : len + 1#usize = ok next) :
    BytewisePrefix bytes
      (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n 10#u64)
        (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub byte 48#u8))) next := by
  obtain ⟨hbound, hn, hdigits⟩ := hp
  obtain ⟨hl, hu, hdval⟩ := bytewise_digit hd
  have hs := UScalar.add_equiv len 1#usize
  rw [ha] at hs
  simp only [Result.match.ok] at hs
  have he : next.val = len.val + 1 := by scalar_tac
  obtain ⟨hget, _⟩ := List.getElem?_eq_some_iff.mp hg
  have htake : bytes.take next.val = bytes.take len.val ++ [byte] := by
    rw [he, List.take_add_one, hg]
    rfl
  refine ⟨by omega, ?_, ?_⟩
  · rw [htake, decimalBytes_append]
    simp only [List.length_singleton, pow_one, decimalBytes, List.foldl_cons,
      List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    change n.bv * 10#64 + (BitVec.setWidth 64 (byte.bv - 48#8)) = _
    rw [hn, BitVec.ofNat_add, BitVec.ofNat_mul]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change (core.num.U8.wrapping_sub byte 48#u8).val % 2 ^ 64 = (byte.val - 48) % 2 ^ 64
    rw [hdval]
  · intro b hm
    rw [htake, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hdigits b hm
    · exact ⟨hl, hu⟩

/-- Every returning bytewise loop retains the exact decimal accumulator of its consumed source prefix. -/
theorem bytewise_natural_loop_source :
    ∀ n len (iter : core.iter.adapters.take.Take (core.slice.iter.Iter U8)) n' len',
      ingest.bytewise_natural_loop n len iter = ok (n', len') →
      iter.iter.i = len.val → BytewisePrefix iter.iter.slice.val n len →
      BytewisePrefix iter.iter.slice.val n' len' := by
  partial_induct ingest.bytewise_natural_loop
  intro loop ih n len iter n' len' h he hp
  dsimp only at h
  simp only [core.iter.adapters.take.IteratorTake.next] at h
  split at h
  · repeat' (first
      | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      | simp only [lift, bind_ok] at h)
    cases Result.ok_injective h
    exact hp
  · simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨remaining, _, h⟩ := bind_eq_ok h
    simp only [core.slice.iter.IteratorSliceIter.next] at h
    split at h
    · rename_i hb
      repeat' (first
        | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        | simp only [lift, bind_ok] at h)
      split at h
      · simp only [bind_ok] at h
        cases Result.ok_injective h
        exact hp
      · rename_i hd
        simp only [bind_ok, Aeneas.Std.bind_assoc] at h
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        have hs := UScalar.add_equiv len 1#usize
        rw [hn] at hs
        simp only [Result.match.ok] at hs
        have hnext : next.val = len.val + 1 := by scalar_tac
        apply ih _ next ⟨⟨iter.iter.slice, iter.iter.i + 1⟩, remaining⟩ n' len' h
          (by simp [he, hnext])
        apply bytewise_prefix_step hp (next := next) (ha := hn)
        · rw [← he]
          simpa only [GetElem.getElem, instGetElemSliceNatLtLengthVal] using
            (List.getElem?_eq_getElem (by simpa [Slice.len_val] using hb))
        · exact hd
    · repeat' (first
        | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        | simp only [lift, bind_ok] at h)
      cases Result.ok_injective h
      exact hp

/-- A successful bytewise fallback reads one to nineteen ASCII digits without modular overflow. -/
theorem bytewise_natural_source {bytes : Slice U8} {n : U64} {len : Usize}
    (h : ingest.bytewise_natural bytes = ok (some (n, len))) :
    NaturalRun bytes.val n len ∧ 1 ≤ len.val ∧ len.val ≤ 19 := by
  unfold ingest.bytewise_natural at h
  simp only [core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default, bind_ok] at h
  obtain ⟨⟨n', len'⟩, hloop, h⟩ := bind_eq_ok h
  have hp := bytewise_natural_loop_source _ _ _ _ _ hloop rfl
    (show BytewisePrefix bytes.val 0#u64 0#usize from by simp [BytewisePrefix, decimalBytes])
  obtain ⟨range, hrange, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b <;> simp [core.bool.Bool.then_some] at h
  obtain ⟨hnum, hlength⟩ := h
  subst n'
  subst len'
  have hlen : 1 ≤ len.val ∧ len.val ≤ 19 := by
    simp only [core.ops.range.RangeInclusive.new, Result.ok.injEq] at hrange
    subst range
    simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le] at hb
    split at hb
    · rename_i hl
      simp only [Result.ok.injEq, decide_eq_true_eq] at hb
      exact ⟨hl, hb⟩
    · simp at hb
  change BytewisePrefix bytes.val n len at hp
  have hbound := decimalBytes_bound hp.2.2
  simp only [List.length_take] at hbound
  have hpow : 10 ^ (bytes.val.take len.val).length ≤ 10 ^ 19 :=
    Nat.pow_le_pow_right (by decide) (by simp; omega)
  have hdecimal : decimalBytes (bytes.val.take len.val) < 2 ^ 64 := by
    norm_num at hpow ⊢
    omega
  refine ⟨⟨hp.1, ?_, hp.2.2⟩, hlen⟩
  have hv := congrArg BitVec.toNat hp.2.1
  simpa only [UScalar.bv_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdecimal] using hv

end
end Kernel.Proof.Reader
