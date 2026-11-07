import Proof.Reader.NaturalSource
import Proof.Reader.JsonUtf8
import Proof.Reader.JsonAssembly
import Std.Data.String.ToNat

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- ASCII byte interpretation preserves its scalar value. -/
theorem ascii_byte_toNat (byte : U8) : (Char.ofNat byte.val).toNat = byte.val := by
  have hv : byte.val.isValidChar := Or.inl (by have := byte.hBounds; scalar_tac)
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

/-- The UTF-8 reading of a nonempty decimal byte string parses to its positional decimal value. -/
theorem decimal_bytes_toNat {bytes : List U8} (hne : bytes ≠ [])
    (hd : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    (String.ofList (bytes.map (fun b => Char.ofNat b.val))).toNat? = some (decimalBytes bytes) := by
  have hchars : ∀ c ∈ bytes.map (fun b => Char.ofNat b.val), c.isDigit := by
    intro c hc
    obtain ⟨byte, hb, rfl⟩ := List.mem_map.mp hc
    rw [Char.isDigit_iff_toNat, ascii_byte_toNat]
    exact hd byte hb
  have hnat := String.isNat_of_isDigit
    (s := String.ofList (bytes.map (fun b => Char.ofNat b.val)))
    (by simpa using hne) (by simpa using hchars)
  rw [String.toNat?_eq_some_ofDigitChars hnat]
  simp only [String.toList_ofList]
  have hfilter : (bytes.map (fun b => Char.ofNat b.val)).filter (· != '_') =
      bytes.map (fun b => Char.ofNat b.val) := by
    apply List.filter_eq_self.mpr
    intro c hc
    have hdigit := hchars c hc
    have hne : c ≠ '_' := by intro h; subst c; simp at hdigit
    simpa using hne
  rw [hfilter]
  simp [Nat.ofDigitChars_eq_foldl, List.foldl_map, ascii_byte_toNat, decimalBytes, Nat.mul_comm]

/-- A nonempty decimal byte string with no redundant leading zero has the JSON integer grammar. -/
theorem decimal_bytes_json {bytes : List U8} (hne : bytes ≠ [])
    (hd : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (hz : 1 < bytes.length → bytes[0]? ≠ some 48#u8) :
    JsonNumber (bytes.map (fun b => Char.ofNat b.val)) := by
  refine ⟨[], bytes.map (fun b => Char.ofNat b.val), [], [], by simp, Or.inl rfl, ?_, Or.inl rfl, Or.inl rfl⟩
  cases bytes with
  | nil => contradiction
  | cons byte tail =>
    have hb := hd byte (by simp)
    have ht : ∀ c ∈ tail.map (fun b => Char.ofNat b.val), '0' ≤ c ∧ c ≤ '9' := by
      intro c hc
      obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hc
      have hb := hd b (by simp [hm])
      change 48 ≤ (Char.ofNat b.val).toNat ∧ (Char.ofNat b.val).toNat ≤ 57
      simpa only [ascii_byte_toNat] using hb
    by_cases hzero : byte = 48#u8
    · subst byte
      have hempty : tail = [] := by
        cases tail with
        | nil => rfl
        | cons b rest => exact (hz (by simp) (by simp)).elim
      subst tail
      exact Or.inl (by decide)
    · apply Or.inr
      refine ⟨Char.ofNat byte.val, tail.map (fun b => Char.ofNat b.val), rfl, ?_, ?_, ht⟩
      · change 49 ≤ (Char.ofNat byte.val).toNat
        rw [ascii_byte_toNat]
        have hv : byte.val ≠ 48 := fun h => hzero (UScalar.eq_of_val_eq h)
        omega
      · change (Char.ofNat byte.val).toNat ≤ 57
        simpa only [ascii_byte_toNat] using hb.2

/-- The mathematical JSON number reader agrees with the decimal value of an ASCII digit string. -/
theorem decimal_bytes_nat {bytes : List U8} (hne : bytes ≠ [])
    (hd : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    (RecordJson.number (String.ofList (bytes.map (fun b => Char.ofNat b.val)))).nat =
      some (decimalBytes bytes) := by
  have hall : (bytes.map (fun b => Char.ofNat b.val)).all (fun c => '0' ≤ c && c ≤ '9') = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨byte, hb, rfl⟩ := List.mem_map.mp hc
    have hdigit := hd byte hb
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change 48 ≤ (Char.ofNat byte.val).toNat ∧ (Char.ofNat byte.val).toNat ≤ 57
    simpa only [ascii_byte_toNat] using hdigit
  simpa only [RecordJson.nat, String.toList_ofList, hall, ↓reduceIte] using decimal_bytes_toNat hne hd

/-- Every successful exact natural cursor has a complete JSON number span with its actual returned value. -/
theorem natural_json {before after : ingest.Exact} {value : U64}
    (h : ingest.Exact.natural before = ok (some value, after)) :
    ∃ text, before.bytes.val.slice before.at.val after.at.val = jsonUtf8 text.toList ∧
      JsonText text.toList (.number text) ∧ (RecordJson.number text).nat = some value.val := by
  obtain ⟨len, _, ha, hr, hp, hz⟩ := natural_source h
  have hlen : (before.bytes.val.drop before.at.val |>.take len.val).length = len.val := by
    rw [List.length_take]
    exact Nat.min_eq_left hr.1
  have hne : (before.bytes.val.drop before.at.val |>.take len.val) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [hlen, List.length_nil] at this
    omega
  have hzero : 1 < (before.bytes.val.drop before.at.val |>.take len.val).length →
      (before.bytes.val.drop before.at.val |>.take len.val)[0]? ≠ some 48#u8 := by
    intro hl
    have hi : 0 < len.val := by omega
    simpa only [List.getElem?_take, hi, ↓reduceIte] using hz (hlen ▸ hl)
  have hslice : before.bytes.val.slice before.at.val after.at.val =
      (before.bytes.val.drop before.at.val |>.take len.val) := by
    simp only [List.slice, ha]
    congr 1
    omega
  let digits := (before.bytes.val.drop before.at.val).take len.val
  let text := String.ofList (digits.map (fun b => Char.ofNat b.val))
  refine ⟨text, ?_, ?_, ?_⟩
  · simp only [text, String.toList_ofList]
    rw [hslice]
    exact (jsonUtf8_ascii digits (fun b hb => by have := hr.2.2 b hb; omega)).symm
  · simpa only [text, String.toList_ofList] using JsonText.atom (.number (decimal_bytes_json hne hr.2.2 hzero))
  · rw [decimal_bytes_nat hne hr.2.2]
    exact congrArg some hr.2.1.symm

end
end Kernel.Proof.Reader
