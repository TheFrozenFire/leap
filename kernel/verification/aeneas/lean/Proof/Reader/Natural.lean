import Proof.Reader.Cursor

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- The bytewise number loop extends a bounded newline-free prefix. -/
theorem bytewise_natural_loop_beforeNewline :
    ∀ n len (iter : core.iter.adapters.take.Take (core.slice.iter.Iter U8)) n' len',
      ingest.bytewise_natural_loop n len iter = ok (n', len') →
      iter.iter.i = len.val →
      BeforeNewline ⟨iter.iter.slice, len⟩ →
      BeforeNewline ⟨iter.iter.slice, len'⟩ := by
  partial_induct ingest.bytewise_natural_loop
  intro f ih n len iter n' len' h he hc
  dsimp only at h
  simp only [core.iter.adapters.take.IteratorTake.next] at h
  split at h
  · repeat' (first
      | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      | simp only [bind_ok, lift] at h)
    cases Result.ok_injective h
    exact hc
  · simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨remaining, _, h⟩ := bind_eq_ok h
    simp only [core.slice.iter.IteratorSliceIter.next] at h
    split at h
    · rename_i hb
      repeat' (first
        | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        | simp only [bind_ok, lift, Aeneas.Std.bind_assoc] at h)
      split at h
      · simp only [bind_ok] at h
        cases Result.ok_injective h
        exact hc
      · rename_i hd
        repeat' (first
          | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          | simp only [bind_ok, lift, Aeneas.Std.bind_assoc] at h)
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        have hadd := UScalar.add_equiv len 1#usize
        rw [hn] at hadd
        simp only [Result.match.ok] at hadd
        have hnext : next.val = len.val + 1 := hadd.2.1
        apply ih _ next ⟨⟨iter.iter.slice, iter.iter.i + 1⟩, remaining⟩ n' len' h
          (by simp [he, hnext])
        refine ⟨by simpa [Slice.len_val, he, hnext] using hb, ?_⟩
        have hbyte : iter.iter.slice.val[iter.iter.i] ≠ Shell.newline := by
          intro hx
          have hx' : iter.iter.slice[iter.iter.i] = Shell.newline := by
            exact hx
          simp only [hx', Shell.newline] at hd
          exact hd (by decide)
        rw [hnext, List.take_add_one]
        simp only [← he, List.getElem?_eq_getElem (by simpa using hb),
          Option.toList_some, List.mem_append, List.mem_singleton, not_or]
        exact ⟨by simpa only [he] using hc.2, Ne.symm hbyte⟩
    · repeat' (first
        | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        | simp only [bind_ok, lift] at h)
      cases Result.ok_injective h
      exact hc

/-- A successful bytewise number scan consumes a bounded newline-free prefix. -/
theorem bytewise_natural_beforeNewline {bytes : Slice U8} {n : U64} {len : Usize}
    (h : ingest.bytewise_natural bytes = ok (some (n, len))) :
    BeforeNewline ⟨bytes, len⟩ := by
  unfold ingest.bytewise_natural at h
  simp only [core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default, bind_ok] at h
  obtain ⟨⟨n', len'⟩, hloop, h⟩ := bind_eq_ok h
  have hc := bytewise_natural_loop_beforeNewline _ _ _ _ _ hloop rfl
    (show BeforeNewline ⟨bytes, 0#usize⟩ from ⟨by simp, by simp⟩)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b <;> simp [core.bool.Bool.then_some] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hc

end

end Kernel.Proof.Reader
