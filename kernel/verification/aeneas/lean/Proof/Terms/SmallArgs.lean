import Proof.Terms.Interning
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The argument list represented inline or on the heap. -/
def argsData (args : small_args.Arguments) : List U32 :=
  match args.repr with
  | .Inline data length => data.val.take length.val
  | .Heap values => values.val

/-- Inline argument buffers occupy at most their eight available cells. -/
def ArgsWF (args : small_args.Arguments) : Prop :=
  match args.repr with
  | .Inline _ length => length.val ≤ 8
  | .Heap _ => True

/-- Spilling copies the remaining inline cells in order. -/
theorem spilled_loop_spec (data : Array U32 8#usize) :
    ∀ values i out, small_args.spilled_loop data values i = ok out →
      out.val = values.val ++ data.val.drop i.val := by
  partial_induct small_args.spilled_loop
  intro rec ih values i out h
  dsimp only at h
  split at h
  · next hlt =>
    obtain ⟨value, hv, h⟩ := bind_eq_ok h
    obtain ⟨values', hp, h⟩ := bind_eq_ok h
    obtain ⟨next, hn, h⟩ := bind_eq_ok h
    have hv' : data.val[i.val]? = some value := by
      unfold Array.index_usize at hv
      split at hv <;> simp_all
    have hs := UScalar.add_equiv i 1#usize
    rw [hn] at hs
    simp only [Result.match.ok] at hs
    rw [ih values' next out h, Kernel.Proof.Levels.vec_push_val hp, hs.2.1]
    rw [List.drop_eq_getElem_cons (List.getElem_of_getElem? hv').choose]
    simp only [List.getElem?_eq_some_iff] at hv'
    simp [hv'.2, List.append_assoc]
  · have hi : data.val.length ≤ i.val := by
      have hl := data.property
      simp [small_args.INLINE, Array.length] at *
      scalar_tac
    cases Result.ok_injective h
    simp [List.drop_eq_nil_iff.mpr hi]

/-- Spilling adds the new argument after the eight inline arguments. -/
theorem spilled_spec {data value out}
    (h : small_args.spilled data value = ok out) : out.val = data.val ++ [value] := by
  unfold small_args.spilled at h
  obtain ⟨capacity, _, h⟩ := bind_eq_ok h
  obtain ⟨values, hs, h⟩ := bind_eq_ok h
  rw [Kernel.Proof.Levels.vec_push_val h, spilled_loop_spec data _ _ _ hs]
  simp [alloc.vec.Vec.with_capacity]

/-- Pushing preserves the argument representation invariant and appends exactly one handle. -/
theorem args_push_spec {args value out} (hw : ArgsWF args)
    (h : small_args.Arguments.push args value = ok out) :
    ArgsWF out ∧ argsData out = argsData args ++ [value] := by
  unfold small_args.Arguments.push at h
  cases he : args.repr with
  | Heap values =>
    simp only [he] at h
    obtain ⟨values', hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨trivial, by simpa [argsData, he] using Kernel.Proof.Levels.vec_push_val hp⟩
  | Inline data length =>
    simp only [he] at h
    have hw : length.val ≤ 8 := by simpa [ArgsWF, he] using hw
    split at h
    · next hlt =>
      obtain ⟨data', hd, h⟩ := bind_eq_ok h
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hs := UScalar.add_equiv length 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hlen : length.val < data.val.length := by simpa [small_args.INLINE] using hlt
      unfold Array.update at hd
      split at hd
      · simp at hd
      · cases Result.ok_injective hd
        refine ⟨by simp [ArgsWF]; simp [small_args.INLINE] at hlt; scalar_tac, ?_⟩
        simp only [argsData, he, hs.2.1, Array.from_val]
        have hltNat : length.val < 8 := by simpa [small_args.INLINE] using hlt
        simp [List.take_add_one, List.take_set, List.getElem?_set, hltNat, List.set_eq_of_length_le]
    · next hge =>
      obtain ⟨values, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have heq : length.val = 8 := by simp [small_args.INLINE] at hge; scalar_tac
      refine ⟨trivial, ?_⟩
      simp only [argsData, he, spilled_spec hs, heq]
      rw [List.take_of_length_le (by have := data.property; simp_all)]

/-- Mutable access to an inline argument prefix writes exactly that prefix back. -/
private theorem inline_mut_spec {data : Array U32 8#usize} {length : Usize} {s back}
    (hw : length.val ≤ 8)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) data ⟨length⟩ = ok (s, back)) :
    s.val = data.val.take length.val ∧
      ∀ s' : Slice U32, s'.val.length = length.val → (back s').val.take length.val = s'.val := by
  have hs := Array.index_mut_SliceIndexRangeToUsizeSlice data
    (core.ops.range.RangeTo.mk length) (by scalar_tac)
  rw [h, WP.spec_ok] at hs
  refine ⟨by simpa [List.slice] using hs.1, ?_⟩
  intro s' hlen
  rw [hs.2.2 s']
  have hsize : s'.val.length ≤ data.val.length := by simp_all
  rw [← hlen]
  have hsize8 : s'.val.length ≤ 8 := by omega
  simp [List.setSlice!, Nat.min_eq_left hsize8, List.take_append]

/-- Mutable argument views expose and replace the complete logical argument list. -/
theorem args_mut_spec {args s back} (hw : ArgsWF args)
    (h : small_args.Arguments.as_mut_slice args = ok (s, back)) :
    s.val = argsData args ∧ ∀ s' : Slice U32, s'.val.length = s.val.length →
      ArgsWF (back s') ∧ argsData (back s') = s'.val := by
  unfold small_args.Arguments.as_mut_slice at h
  cases he : args.repr with
  | Heap values =>
    simp only [he] at h
    simp only [alloc.vec.Vec.as_mut_slice, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨by simp [argsData, he, alloc.vec.Vec.val], fun _ _ => ⟨trivial, rfl⟩⟩
  | Inline data length =>
    simp only [he] at h
    have hw : length.val ≤ 8 := by simpa [ArgsWF, he] using hw
    split at h
    · obtain ⟨⟨slice, write⟩, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hv, hb⟩ := inline_mut_spec hw hs
      refine ⟨by simpa [argsData, he] using hv, ?_⟩
      intro s' hlen
      refine ⟨hw, hb s' ?_⟩
      rw [hlen, hv, List.length_take]
      have hl : data.val.length = 8 := by simpa using data.property
      omega
    · next hge =>
      have heq : length = small_args.INLINE := by simp [small_args.INLINE] at *; scalar_tac
      subst length
      obtain ⟨⟨slice, write⟩, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hv, hb⟩ := inline_mut_spec (by simp [small_args.INLINE]) hs
      refine ⟨by simpa [argsData, he] using hv, ?_⟩
      intro s' hlen
      refine ⟨hw, hb s' ?_⟩
      rw [hlen, hv, List.length_take]
      simp [small_args.INLINE]

/-- Reversal preserves the argument representation invariant and reverses its logical list. -/
theorem args_reverse_spec {args out} (hw : ArgsWF args)
    (h : small_args.Arguments.reverse args = ok out) :
    ArgsWF out ∧ argsData out = (argsData args).reverse := by
  unfold small_args.Arguments.reverse at h
  obtain ⟨⟨s, back⟩, hs, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  obtain ⟨hv, hb⟩ := args_mut_spec hw hs
  obtain ⟨hw', hv'⟩ := hb (core.slice.Slice.reverse s) (by simp [core.slice.Slice.reverse])
  exact ⟨hw', by simpa [core.slice.Slice.reverse, hv] using hv'⟩

/-- A new argument buffer represents the empty argument list. -/
theorem args_new_spec {args} (h : small_args.Arguments.new = ok args) :
    ArgsWF args ∧ argsData args = [] := by
  cases Result.ok_injective h
  exact ⟨by simp [ArgsWF], by simp [argsData]⟩

end Kernel.Proof.Terms
