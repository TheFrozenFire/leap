module

public import LeapRefinement.Image.LoaderAgrees

/-!
# The flat writer's stream

`flat::writer::Writer` streams a base into any sink with `Write` and `Seek`: 632 zero bytes for
the header, then the sections in order, each padded to eight bytes, then the header over the
zeros. It touches the sink only through the trait dictionaries.

`FileSink` is a positioned byte file, and `SinkFollows` the premise that a sink's successful
`write_all`, `seek`, `stream_position` and `flush` calls act on an abstraction of its state as on
that file. `WriterAt` is the writer's state: the sink holds the zero header and the ended sections
padded, then the open section, with the cursor at the end.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-- A positioned byte file: its contents and its cursor. -/
structure FileSink where
  bytes : List U8
  pos : Nat

/-- A write at the cursor: an empty write changes nothing; otherwise a hole before the cursor is
filled with zeros, the written bytes overwrite those at the cursor, the rest is kept, and the
cursor moves past the written bytes. -/
def FileSink.put (f : FileSink) (s : List U8) : FileSink :=
  if s = [] then f
  else ⟨f.bytes.take f.pos ++ List.replicate (f.pos - f.bytes.length) 0#u8 ++ s ++
      f.bytes.drop (f.pos + s.length), f.pos + s.length⟩

/-- The position a seek moves to: a representable nonnegative offset from the start, the end or
the cursor. -/
def FileSink.seekPos (f : FileSink) : Kernel.core.io.seek.SeekFrom → Option Nat
  | .Start k => some k.val
  | .End k =>
    let n : Int := f.bytes.length + k.val
    if 0 ≤ n ∧ n < 2 ^ 64 then some n.toNat else none
  | .Current k =>
    let n : Int := f.pos + k.val
    if 0 ≤ n ∧ n < 2 ^ 64 then some n.toNat else none

/-- A sink whose successful `write_all`, `seek`, `stream_position` and `flush` calls, the four the
writer makes, act on `abs` of its state as on a positioned byte file. For a buffered sink `abs` is
the logical contents with the buffer applied: the underlying file holds them in a state after a
flush, and the writer's last call is a flush. It leaves unrelated error returns, the sink's own
partial writes inside `write_all`, other writers to the same file (the staging ownership premise)
and durability. -/
structure SinkFollows {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
    (abs : W → FileSink) : Prop where
  write_all : ∀ w s w', wi.write_all w s = Result.ok (.Ok (), w') → abs w' = (abs w).put s.val
  flush : ∀ w w', wi.flush w = Result.ok (.Ok (), w') → abs w' = abs w
  seek : ∀ w p n w', si.seek w p = Result.ok (.Ok n, w') →
    (abs w).seekPos p = some n.val ∧ abs w' = { abs w with pos := n.val }
  stream_position : ∀ w n w', si.stream_position w = Result.ok (.Ok n, w') →
    n.val = (abs w).pos ∧ abs w' = abs w

/-- A section padded to eight bytes, as `end_section` closes it. -/
def padTo8 (s : List U8) : List U8 := s ++ List.replicate ((8 - s.length % 8) % 8) 0#u8

/-- The bytes after the header: the ended sections padded, then the open one. -/
def writerBody (done : List (List U8)) (cur : List U8) : List U8 := (done.map padTo8).flatten ++ cur

/-- The length a section's counter holds: its byte count, wrapped as `u64` arithmetic wraps. -/
def lenOf (done : List (List U8)) (cur : List U8) (i : Nat) : Nat :=
  (if h : i < done.length then done[i].length else if i = done.length then cur.length else 0) % 2 ^ 64

/-- The zero bytes reserved for the header. -/
def zeroHeader : List U8 := (Array.to_slice (Array.repeat 632#usize 0#u8)).val

theorem zeroHeader_length : zeroHeader.length = 632 := by
  rw [zeroHeader, Array.val_to_slice, (Array.repeat 632#usize 0#u8).property]
  rfl

/-- The state of a writer whose sections `done` have ended and whose open section holds `cur`. -/
structure WriterAt {W : Type} (abs : W → FileSink) (x : Kernel.flat.writer.Writer W)
    (done : List (List U8)) (cur : List U8) : Prop where
  current : x.current.val = done.length + 1
  le : done.length ≤ 17
  closed : done.length = 17 → cur = []
  file : abs x.w = ⟨zeroHeader ++ writerBody done cur, 632 + (writerBody done cur).length⟩
  lens : ∀ i, i < 17 → (x.lens.val.getD i 0#u64).val = lenOf done cur i
  integral : ∀ i (h : i < done.length), (done[i].length % 2 ^ 64) % widths.getD i 1 = 0

theorem put_nil (f : FileSink) : f.put [] = f := by simp [FileSink.put]

theorem put_end {f : FileSink} (h : f.pos = f.bytes.length) (s : List U8) :
    f.put s = ⟨f.bytes ++ s, f.pos + s.length⟩ := by
  unfold FileSink.put
  split
  · subst_vars; simp
  · simp [h]

theorem err_ne_ok {T E : Type} {e : E} {x : T} :
    (Result.ok (core.result.Result.Err e) : Result (core.result.Result T E)) ≠ Result.ok (.Ok x) :=
  fun h => nomatch Result.ok_injective h

/-- A refusal `do let e ← flat.bad m; ok (Err e)` does not return `Ok`. -/
theorem bad_ne_ok {T : Type} {m} {x : T} :
    (do let e ← _root_.flat.bad m; Result.ok (core.result.Result.Err e) :
      Result (core.result.Result T core.io.error.Error)) ≠ Result.ok (.Ok x) := by
  intro h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact err_ne_ok h

theorem writer_new {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {w : W} {x : Kernel.flat.writer.Writer W}
    (h : Kernel.flat.writer.Writer.new wi si w = Result.ok (.Ok x)) : WriterAt abs x [] [] := by
  unfold Kernel.flat.writer.Writer.new at h
  obtain ⟨⟨r, w1⟩, c1, h⟩ := bind_eq_ok h
  rcases r with p | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h err_ne_ok
  obtain ⟨hp, hw1⟩ := hs.stream_position _ _ _ c1
  split at h
  · exact absurd h bad_ne_ok
  rename_i hp0
  obtain ⟨⟨r, w2⟩, c2, h⟩ := bind_eq_ok h
  rcases r with n | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h err_ne_ok
  obtain ⟨hn, hw2⟩ := hs.seek _ _ _ _ c2
  split at h
  · exact absurd h bad_ne_ok
  rename_i hn0
  obtain ⟨s, hsl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, w3⟩, c3, h⟩ := bind_eq_ok h
  rcases r with u | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h err_ne_ok
  have hw3 := hs.write_all _ _ _ c3
  have hx := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at hx
  subst hx
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp0 hn0
  subst hp0 hn0
  simp only [lift] at hsl
  have hs' := Result.ok_injective hsl
  subst hs'
  simp only [FileSink.seekPos] at hn
  have hlen : (abs w).bytes.length = 0 := by
    have hz : ((0#u64 : U64).val) = 0 := rfl
    have h0 : ((0#i64 : I64).val) = 0 := rfl
    rw [hz] at hn
    rw [h0, Int.add_zero] at hn
    rw [hw1] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      omega
    · cases hn
  have hnil : (abs w).bytes = [] := List.eq_nil_of_length_eq_zero hlen
  have hrep : ∀ {α : Type} (n : Usize) (a : α), (Array.repeat n a).val = List.replicate n.val a :=
    fun n a => Array.repeat_val n a
  have h632 : (632#usize : Usize).val = 632 := rfl
  refine ⟨rfl, by simp, by simp, ?_, ?_, fun i h => by simp at h⟩
  · have e2 : abs w2 = ⟨[], 0⟩ := by
      rw [hw2, hw1]
      cases hA : abs w
      simp only [hA] at hnil
      subst hnil
      rfl
    have hsv : (Array.to_slice (Array.repeat 632#usize 0#u8)).val = zeroHeader := by rw [zeroHeader]
    have hb : writerBody [] [] = [] := rfl
    rw [hw3, e2, put_end rfl, hsv, hb, List.nil_append, List.append_nil, Nat.zero_add,
      zeroHeader_length]
    rfl
  · intro i hi
    have h17 : (17#usize : Usize).val = 17 := rfl
    show ((Array.repeat 17#usize 0#u64).val.getD i 0#u64).val = lenOf [] [] i
    rw [hrep, h17, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    unfold lenOf
    simp [hi]

end Leap.Image
