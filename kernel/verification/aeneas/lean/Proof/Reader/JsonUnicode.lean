import Proof.Reader.JsonParser

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

private theorem byte_char_nat (b : U8) : (Char.ofNat b.val).toNat = b.val := by
  have hb := b.hBounds
  have hv : b.val.isValidChar := Or.inl (by scalar_tac)
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

private theorem hex_digit_decimal {b digit : U8} (_hl : 48#u8 ≤ b) (hr : b ≤ 57#u8)
    (h : b - 48#u8 = ok digit) : HexDigit (Char.ofNat b.val) digit.val := by
  have hs := UScalar.sub_equiv b 48#u8
  rw [h] at hs
  simp only [Result.match.ok] at hs
  apply Or.inl
  change 48 ≤ (Char.ofNat b.val).toNat ∧ (Char.ofNat b.val).toNat ≤ 57 ∧
    digit.val = (Char.ofNat b.val).toNat - 48
  rw [byte_char_nat]
  scalar_tac

private theorem hex_digit_letter {b digit diff : U8} {base : U8}
    (hb : base = 97#u8 ∨ base = 65#u8) (hl : base ≤ b)
    (hr : b.val ≤ base.val + 5)
    (hs : b - base = ok diff) (ha : diff + 10#u8 = ok digit) :
    HexDigit (Char.ofNat b.val) digit.val := by
  have hsub := UScalar.sub_equiv b base
  rw [hs] at hsub
  simp only [Result.match.ok] at hsub
  have hadd := UScalar.add_equiv diff 10#u8
  rw [ha] at hadd
  simp only [Result.match.ok] at hadd
  rcases hb with rfl | rfl
  · apply Or.inr ∘ Or.inl
    change 97 ≤ (Char.ofNat b.val).toNat ∧ (Char.ofNat b.val).toNat ≤ 102 ∧
      digit.val = (Char.ofNat b.val).toNat - 97 + 10
    rw [byte_char_nat]
    scalar_tac
  · apply Or.inr ∘ Or.inr
    change 65 ≤ (Char.ofNat b.val).toNat ∧ (Char.ofNat b.val).toNat ≤ 70 ∧
      digit.val = (Char.ofNat b.val).toNat - 65 + 10
    rw [byte_char_nat]
    scalar_tac

/-- Every byte consumed by the generated Unicode scanner is a declarative hexadecimal digit, and the returned unit is their exact base-sixteen accumulation. -/
theorem json_unicode_digits_result :
    ∀ (iter : core.slice.iter.Iter U8) (unit result : U32),
      json.unicode_escape_loop iter unit = ok (.inl result) →
      ∃ digits : List Nat,
        List.Forall₂ HexDigit ((iter.slice.val.drop iter.i).map (fun b => Char.ofNat b.val)) digits ∧
        result.val = digits.foldl (fun n d => 16 * n + d) unit.val := by
  partial_induct json.unicode_escape_loop
  intro f ih iter unit result h
  dsimp only at h
  simp only [core.slice.iter.IteratorSliceIter.next] at h
  split at h
  · rename_i hbound
    simp only [bind_ok] at h
    generalize hb : iter.slice[iter.i] = b at h
    dsimp! only at h
    change iter.slice.val[iter.i] = b at hb
    have hdrop : iter.slice.val.drop iter.i = b :: iter.slice.val.drop (iter.i + 1) := by
      simpa only [hb] using List.drop_eq_getElem_cons hbound
    have finish (digit : U8) (hd : HexDigit (Char.ofNat b.val) digit.val)
        (h : (do
          let product ← unit * 16#u32
          let digit32 ← lift (core.convert.num.FromU32U8.from digit)
          let next ← product + digit32
          f { iter with i := iter.i + 1 } next) = ok (.inl result)) :
        ∃ digits : List Nat,
          List.Forall₂ HexDigit ((iter.slice.val.drop iter.i).map (fun b => Char.ofNat b.val)) digits ∧
          result.val = digits.foldl (fun n d => 16 * n + d) unit.val := by
      obtain ⟨product, hp, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      obtain ⟨digits, hdigits, he⟩ := ih { iter with i := iter.i + 1 } next result h
      change UScalar.mul unit 16#u32 = ok product at hp
      have hm := UScalar.mul_equiv unit 16#u32
      rw [hp] at hm
      simp only [Result.match.ok] at hm
      have ha := UScalar.add_equiv product (core.convert.num.FromU32U8.from digit)
      rw [hn] at ha
      simp only [Result.match.ok] at ha
      refine ⟨digit.val :: digits, ?_, ?_⟩
      · rw [hdrop, List.map_cons]
        exact .cons hd hdigits
      · simp only [List.foldl_cons]
        have heq : next.val = 16 * unit.val + digit.val := by
          have hc := core.convert.num.FromU32U8.from_val_eq digit
          scalar_tac
        simpa only [heq] using he
    by_cases h0 : 48#u8 ≤ b
    · by_cases h1 : b ≤ 57#u8
      · simp only [h0, h1, ↓reduceIte, Std.bind_assoc, bind_ok] at h
        obtain ⟨digit, hd, h⟩ := bind_eq_ok h
        exact finish digit (hex_digit_decimal h0 h1 hd) h
      · simp only [h0, h1, ↓reduceIte, bind_ok] at h
        by_cases h2 : 97#u8 ≤ b
        · by_cases h3 : b ≤ 102#u8
          · simp only [h2, h3, ↓reduceIte, Std.bind_assoc, bind_ok] at h
            obtain ⟨diff, hs, h⟩ := bind_eq_ok h
            obtain ⟨digit, ha, h⟩ := bind_eq_ok h
            exact finish digit (hex_digit_letter (Or.inl rfl) h2 (by scalar_tac) hs ha) h
          · simp only [h2, h3, ↓reduceIte, bind_ok] at h
            have h4 : 65#u8 ≤ b := by scalar_tac
            have h5 : ¬ b ≤ 70#u8 := by scalar_tac
            simp only [h4, h5, ↓reduceIte, Std.bind_assoc, bind_ok] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            simp at h
        · simp only [h2, ↓reduceIte, bind_ok] at h
          by_cases h4 : 65#u8 ≤ b
          · by_cases h5 : b ≤ 70#u8
            · simp only [h4, h5, ↓reduceIte, Std.bind_assoc, bind_ok] at h
              obtain ⟨diff, hs, h⟩ := bind_eq_ok h
              obtain ⟨digit, ha, h⟩ := bind_eq_ok h
              exact finish digit (hex_digit_letter (Or.inr rfl) h4 (by scalar_tac) hs ha) h
            · simp only [h4, h5, ↓reduceIte, Std.bind_assoc, bind_ok] at h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              simp at h
          · simp only [h4, ↓reduceIte, Std.bind_assoc, bind_ok] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            simp at h
    · have h2 : ¬ 97#u8 ≤ b := by scalar_tac
      have h4 : ¬ 65#u8 ≤ b := by scalar_tac
      simp only [h0, h2, h4, ↓reduceIte, Std.bind_assoc, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
  · rename_i hbound
    simp only [bind_ok] at h
    change ok (Sum.inl unit : U32 ⊕ error_ast.Error) = ok (.inl result) at h
    simp only [Result.ok.injEq, Sum.inl.injEq] at h
    subst result
    refine ⟨[], ?_, rfl⟩
    rw [List.drop_eq_nil_iff.mpr (by simpa using hbound)]
    exact .nil

end

end Kernel.Proof.Reader
