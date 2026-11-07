import Proof.Reader.DecimalBytes

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- A returned numeric run reads exactly its bounded ASCII digit prefix. -/
def NaturalRun (bytes : List U8) (value : U64) (length : Usize) : Prop :=
  length.val ≤ bytes.length ∧ value.val = decimalBytes (bytes.take length.val) ∧
    ∀ byte ∈ bytes.take length.val, 48 ≤ byte.val ∧ byte.val ≤ 57

/-- The generated power table contains its indexed decimal power. -/
theorem powers_of_ten_value {run : Usize} {power : U64}
    (hr : run.val < 8) (h : Array.index_usize ingest.POWERS_OF_TEN run = ok power) :
    power.val = 10 ^ run.val := by
  have hs := Array.index_usize_spec ingest.POWERS_OF_TEN run (by simpa [ingest.POWERS_OF_TEN] using hr)
  rw [h, WP.spec_ok] at hs
  subst power
  have he : run.val = 0 ∨ run.val = 1 ∨ run.val = 2 ∨ run.val = 3 ∨
      run.val = 4 ∨ run.val = 5 ∨ run.val = 6 ∨ run.val = 7 := by omega
  rcases he with he | he | he | he | he | he | he | he <;>
    simp [ingest.POWERS_OF_TEN, he, Array.make, Array.from_val]

/-- A successful packed decimal probe returns the unbounded value of exactly its consumed ASCII bytes. -/
theorem swar_natural_source {bytes : Slice U8} {value : U64} {len : Usize}
    (h : ingest.swar_natural bytes = ok (some (value, len))) : NaturalRun bytes.val value len := by
  unfold ingest.swar_natural at h
  obtain ⟨w0, hw0, h⟩ := bind_eq_ok h
  cases w0 with
  | none => simp at h
  | some w0 =>
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨hb0, he0, _⟩ := swar_word_run hw0 hr0
    split at h
    · split at h
      · rename_i hz
        have hzero : r0.val = 0 := by scalar_tac
        cases Option.some.inj (Result.ok_injective h)
        simp [NaturalRun, hzero, decimalBytes]
      · rename_i hne
        obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
        obtain ⟨hv, hd⟩ := swar_word_value hw0 hr0 (by scalar_tac) hv0
        cases Option.some.inj (Result.ok_injective h)
        exact ⟨by simpa using he0, by simpa [List.slice] using hv, by simpa [List.slice] using hd⟩
    · rename_i hb
      have he : r0 = 8#usize := UScalar.eq_of_val_eq (by scalar_tac)
      subst r0
      obtain ⟨w1, hw1, h⟩ := bind_eq_ok h
      cases w1 with
      | none => simp at h
      | some w1 =>
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨hb1, he1, _⟩ := swar_word_run hw1 hr1
        split at h
        · obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
          obtain ⟨hv, hd⟩ := swar_word_value hw0 hr0 (by decide) hv0
          cases Option.some.inj (Result.ok_injective h)
          exact ⟨by simpa using he0, by simpa [List.slice] using hv, by simpa [List.slice] using hd⟩
        · simp at h
        · rename_i hne hne8
          obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
          obtain ⟨power, hp, h⟩ := bind_eq_ok h
          obtain ⟨product, hm, h⟩ := bind_eq_ok h
          obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
          obtain ⟨total, ha, h⟩ := bind_eq_ok h
          obtain ⟨stop, hs, h⟩ := bind_eq_ok h
          cases Option.some.inj (Result.ok_injective h)
          obtain ⟨hv0', hd0⟩ := swar_word_value hw0 hr0 (by decide) hv0
          obtain ⟨hv1', hd1⟩ := swar_word_value hw1 hr1 (by scalar_tac) hv1
          have hpower := powers_of_ten_value (by scalar_tac) hp
          change UScalar.mul v0 power = ok product at hm
          have hmul := UScalar.mul_equiv v0 power
          rw [hm] at hmul
          simp only [Result.match.ok] at hmul
          have hadd := UScalar.add_equiv product v1
          rw [ha] at hadd
          simp only [Result.match.ok] at hadd
          have hstop := UScalar.add_equiv 8#usize r1
          rw [hs] at hstop
          simp only [Result.match.ok] at hstop
          have hlen : len.val = 8 + r1.val := by scalar_tac
          have hsplit : bytes.val.take len.val = bytes.val.take 8 ++ bytes.val.slice 8 (8 + r1.val) := by
            rw [hlen, List.slice, ← List.take_add]
            congr 1
            omega
          have hsuffix : (bytes.val.slice 8 (8 + r1.val)).length = r1.val := by
            simp only [List.slice, List.length_take, List.length_drop]
            have he1' : 8 + r1.val ≤ bytes.val.length := he1
            omega
          refine ⟨by simpa [hlen] using he1, ?_, ?_⟩
          · rw [hsplit, decimalBytes_append, hsuffix]
            have hv0'' : v0.val = decimalBytes (bytes.val.take 8) := by simpa [List.slice] using hv0'
            have hv1'' : v1.val = decimalBytes (bytes.val.slice 8 (8 + r1.val)) := hv1'
            rw [hadd.2.1, hmul.2.1, hpower, hv0'', hv1'']
          · intro byte hm
            rw [hsplit, List.mem_append] at hm
            rcases hm with hm | hm
            · exact hd0 byte (by simpa [List.slice] using hm)
            · exact hd1 byte hm

end
end Kernel.Proof.Reader
