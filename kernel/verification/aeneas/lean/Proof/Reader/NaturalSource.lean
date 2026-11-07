import Proof.Reader.BytewiseNatural

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- A successful exact numeric cursor has consumed a nonempty decimal run with no redundant leading zero. -/
def NaturalSpan (before after : ingest.Exact) (value : U64) : Prop :=
  ∃ len : Usize, after.bytes = before.bytes ∧ after.at.val = before.at.val + len.val ∧
    NaturalRun (before.bytes.val.drop before.at.val) value len ∧ 0 < len.val ∧
    (1 < len.val → (before.bytes.val.drop before.at.val)[0]? ≠ some 48#u8)

/-- Reading the first byte of a nonempty numeric suffix exposes its exact source byte. -/
theorem numeric_first_byte {bytes : Slice U8} {n : U64} {len : Usize} {byte : U8}
    (hp : NaturalRun bytes.val n len) (hne : 0 < len.val)
    (h : Slice.index_usize bytes 0#usize = ok byte) : bytes.val[0]? = some byte := by
  have hb : 0 < bytes.val.length := by have := hp.1; omega
  have hs := Slice.index_usize_spec bytes 0#usize (by simpa using hb)
  rw [h, WP.spec_ok] at hs
  simpa only [show (0#usize : Usize).val = 0 from rfl, hs] using List.getElem?_eq_getElem hb

/-- Every successful generated exact number cursor reads its source's exact decimal value and JSON integer spelling. -/
theorem natural_source {c out : ingest.Exact} {number : U64}
    (h : ingest.Exact.natural c = ok (some number, out)) : NaturalSpan c out number := by
  unfold ingest.Exact.natural at h
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨parsed, hp, h⟩ := bind_eq_ok h
    obtain ⟨selected, hs, h⟩ := bind_eq_ok h
    have hselected : (fun choice : (U64 × Usize) ⊕ (Option U64 × ingest.Exact) => match choice with
        | .inl pair => NaturalRun (c.bytes.drop c.at).val pair.1 pair.2 ∧ 0 < pair.2.val
        | .inr result => result = (none, c)) selected := by
      cases parsed with
      | none =>
        obtain ⟨fallback, hf, hs⟩ := bind_eq_ok hs
        cases fallback with
        | none => cases Result.ok_injective hs; rfl
        | some pair =>
          cases Result.ok_injective hs
          have hr := bytewise_natural_source hf
          exact ⟨hr.1, by have := hr.2.1; omega⟩
      | some pair =>
        rcases pair with ⟨n, len⟩
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at hs
        split at hs
        · cases Result.ok_injective hs; rfl
        · rename_i hn
          cases Result.ok_injective hs
          exact ⟨swar_natural_source hp, by scalar_tac⟩
    cases selected with
    | inr result =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at hselected h
      subst result
      simp at h
    | inl pair =>
      rcases pair with ⟨n, len⟩
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at hselected h
      obtain ⟨hr, hpos⟩ := hselected
      have finish : ∀ next, c.at + len = ok next →
          (1 < len.val → (c.bytes.val.drop c.at.val)[0]? ≠ some 48#u8) →
          NaturalSpan c {c with «at» := next} n := by
        intro next hn hz
        have hadd := UScalar.add_equiv c.at len
        rw [hn] at hadd
        simp only [Result.match.ok] at hadd
        exact ⟨len, rfl, hadd.2.1, by simpa only [Slice.drop, Slice.from_val] using hr, hpos, hz⟩
      split at h
      · obtain ⟨byte, hb, h⟩ := bind_eq_ok h
        have hbyte := numeric_first_byte hr hpos hb
        simp only [Slice.drop, Slice.from_val] at hbyte
        split at h
        · simp at h
        · rename_i hne
          obtain ⟨next, hn, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          apply finish next hn
          intro _ he
          have hx := Option.some.inj (hbyte.symm.trans he)
          exact hne hx
      · rename_i hlen
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        apply finish next hn
        intro hi
        have hsmall : len.val ≤ 1 := by scalar_tac
        omega
  · simp at h

end
end Kernel.Proof.Reader
