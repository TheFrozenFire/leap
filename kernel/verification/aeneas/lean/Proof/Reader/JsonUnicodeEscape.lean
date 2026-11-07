import Proof.Reader.JsonUnicode
import Aeneas.Std.Array.ArraySlice

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A declarative hexadecimal digit fits in four bits. -/
theorem json_hex_digit_bound {c : Char} {n : Nat} (h : HexDigit c n) : n < 16 := by
  rcases h with ⟨hl, hr, rfl⟩ | ⟨hl, hr, rfl⟩ | ⟨hl, hr, rfl⟩ <;>
    change _ ≤ c.toNat at hl <;> change c.toNat ≤ _ at hr <;> norm_num at hl hr ⊢ <;> omega

/-- Four scanned hexadecimal digits satisfy the declarative hex-quad grammar with a 16-bit value. -/
theorem json_unicode_quad {hex : Slice U8} {unit : U32}
    (hlen : hex.val.length = 4)
    (h : json.unicode_escape_loop ⟨hex, 0⟩ 0#u32 = ok (.inl unit)) :
    HexQuad (hex.val.map (fun b => Char.ofNat b.val)) unit.val ∧ unit.val < 65536 := by
  obtain ⟨digits, hd, he⟩ := json_unicode_digits_result _ _ _ h
  simp only [List.drop_zero] at hd
  have hdlen : digits.length = 4 := by simpa only [List.length_map, hlen] using hd.length_eq.symm
  have hc := List.eq_getElem_of_length_eq_four
    (hex.val.map (fun b => Char.ofNat b.val)) (by simpa using hlen)
  have hn := List.eq_getElem_of_length_eq_four digits hdlen
  obtain ⟨a, b, c, d, hcs⟩ : ∃ a b c d, hex.val.map (fun b => Char.ofNat b.val) = [a, b, c, d] := ⟨_, _, _, _, hc⟩
  obtain ⟨w, x, y, z, hds⟩ : ∃ w x y z, digits = [w, x, y, z] := ⟨_, _, _, _, hn⟩
  rw [hcs, hds] at hd
  simp only [List.forall₂_cons] at hd
  rw [hds] at he
  simp only [List.foldl_cons, List.foldl_nil, UScalar.ofNatCore_val_eq, Nat.mul_zero, Nat.zero_add] at he
  have hw := json_hex_digit_bound hd.1
  have hx := json_hex_digit_bound hd.2.1
  have hy := json_hex_digit_bound hd.2.2.1
  have hz := json_hex_digit_bound hd.2.2.2.1
  constructor
  · exact ⟨a, b, c, d, w, x, y, z, hcs, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, by omega⟩
  · omega

private theorem option_bytes_ne_false {actual : Option (Slice U8)} {expected : Slice U8}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      actual (some expected) = ok false) : actual = some expected := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨equal, he, h⟩ := bind_eq_ok h
  cases actual with
  | none =>
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Result.ok.injEq] at he
    subst equal
    simp at h
  | some actual =>
    change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 actual expected = ok equal at he
    have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 actual expected
      (by intro x y; simp [core.cmp.impls.PartialEqU8.ne, spec_ok])
    rw [he] at hs
    simp only [spec_ok] at hs
    cases equal with
    | false => simp at h
    | true => exact congrArg some (hs.mp rfl)

/-- Successful Unicode-escape parsing consumes the exact backslash-u prefix and four declarative hex digits. -/
theorem json_unicode_escape_result {bytes : Slice U8} {at_ : Usize} {unit : U32}
    (h : json.unicode_escape bytes at_ = ok (.Ok unit)) :
    at_.val + 6 ≤ bytes.val.length ∧
      bytes.val.slice at_.val (at_.val + 2) = [92#u8, 117#u8] ∧
      HexQuad ((bytes.val.slice (at_.val + 2) (at_.val + 6)).map (fun b => Char.ofNat b.val)) unit.val ∧
      unit.val < 65536 := by
  unfold json.unicode_escape at h
  obtain ⟨prefixEnd, hp, h⟩ := bind_eq_ok h
  obtain ⟨prefixOpt, hprefix, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨different, hdifferent, h⟩ := bind_eq_ok h
  cases different with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    have hmatch := option_bytes_ne_false hdifferent
    have hpadd := UScalar.add_equiv at_ 2#usize
    rw [hp] at hpadd
    simp only [Result.match.ok] at hpadd
    obtain ⟨escapeEnd, he, h⟩ := bind_eq_ok h
    obtain ⟨hex, hhex, h⟩ := bind_eq_ok h
    have headd := UScalar.add_equiv at_ 6#usize
    rw [he] at headd
    simp only [Result.match.ok] at headd
    cases hex with
    | none =>
      simp only [core.option.Option.ok_or_else, Std.bind_assoc, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some hex =>
      simp only [core.option.Option.ok_or_else, bind_ok,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at h
      obtain ⟨scanned, hs, h⟩ := bind_eq_ok h
      cases scanned with
      | inr err => simp at h
      | inl value =>
        cases core.result.Result.Ok.inj (Result.ok_injective h)
        have hprefix' := hprefix.trans (congrArg ok hmatch)
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hprefix'
        split at hprefix'
        · rename_i hbprefix
          simp only [Result.ok.injEq, Option.some.injEq] at hprefix'
          have hprefixBytes := congrArg Slice.val hprefix'
          rw [Array.val_to_slice, Array.make_val] at hprefixBytes
          rw [Slice.from_val] at hprefixBytes
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hhex
          split at hhex
          · rename_i hbhex
            simp only [Result.ok.injEq, Option.some.injEq] at hhex
            have hhexBytes := congrArg Slice.val hhex
            rw [Slice.from_val] at hhexBytes
            have hpval : prefixEnd.val = at_.val + 2 := by scalar_tac
            have heval : escapeEnd.val = at_.val + 6 := by scalar_tac
            have hbhex' : escapeEnd.val ≤ bytes.val.length := hbhex.2
            have hlen : hex.val.length = 4 := by
              rw [← hhexBytes]
              simp only [List.slice, List.length_take, List.length_drop]
              omega
            obtain ⟨hquad, hbound⟩ := json_unicode_quad hlen hs
            refine ⟨by scalar_tac, ?_, ?_, hbound⟩
            · simpa only [hpval] using hprefixBytes
            · simpa only [← hhexBytes, hpval, heval] using hquad
          · simp at hhex
        · simp at hprefix'

end

end Kernel.Proof.Reader
