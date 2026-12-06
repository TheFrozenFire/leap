module

public import LeapRefinement.Image.DecodeAgrees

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
  integral : ∀ i (h : i < done.length), (done[i].length % 2 ^ 64) % widths.getD i 0 = 0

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
    (h : Kernel.flat.writer.Writer.new wi si w = Result.ok (.Ok x)) : WriterAt abs x List.nil List.nil := by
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
    have hb : writerBody List.nil List.nil = List.nil := rfl
    rw [hw3, e2, put_end rfl, hsv, hb, List.nil_append, List.append_nil, Nat.zero_add,
      zeroHeader_length]
    rfl
  · intro i hi
    have h17 : (17#usize : Usize).val = 17 := rfl
    show ((Array.repeat 17#usize 0#u64).val.getD i 0#u64).val = lenOf List.nil List.nil i
    rw [hrep, h17, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    unfold lenOf
    simp [hi]

theorem rem_val {ty : UScalarTy} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x % y = Result.ok z) :
    z.val = x.val % y.val := by
  obtain ⟨z', h', p⟩ := spec_eq_ok (UScalar.rem_spec x hy)
  rw [h] at h'
  cases Result.ok_injective h'
  exact p

theorem fail_ne_ok {α : Type} {e : Error} {x : α} : (Result.fail e : Result α) ≠ Result.ok x := by
  intro h; simp at h

theorem lenOf_cur (done : List (List U8)) (cur : List U8) :
    lenOf done cur done.length = cur.length % 2 ^ 64 := by
  simp [lenOf]

theorem writerBody_close (done : List (List U8)) (cur : List U8) :
    writerBody (done ++ [cur]) List.nil = writerBody done cur ++ List.replicate ((8 - cur.length % 8) % 8) 0#u8 := by
  simp [writerBody, padTo8]

theorem usize_wsub (x y : Usize) : Usize.wrapping_sub x y = UScalar.wrapping_sub x y := rfl
theorem usize_wadd (x y : Usize) : Usize.wrapping_add x y = UScalar.wrapping_add x y := rfl
theorem u64_wsub (x y : U64) : U64.wrapping_sub x y = UScalar.wrapping_sub x y := rfl
theorem u64_wadd (x y : U64) : U64.wrapping_add x y = UScalar.wrapping_add x y := rfl

theorem usize_big : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

/-- `current - 1` of a writer within its sections. -/
theorem wsub_one {c : Usize} {n : Nat} (hc : c.val = n + 1) : (Usize.wrapping_sub c 1#usize).val = n := by
  rw [usize_wsub, UScalar.wrapping_sub_val_eq, hc, UScalar.size_def]
  have : (1#usize : Usize).val = 1 := rfl
  rw [this]
  have := c.hBounds
  rw [hc] at this
  have hb := usize_big
  rw [show n + 1 + (2 ^ UScalarTy.Usize.numBits - 1) = n + 2 ^ UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem wadd_one {c : Usize} {n : Nat} (hc : c.val = n) (hn : n + 1 < 2 ^ 32) :
    (Usize.wrapping_add c 1#usize).val = n + 1 := by
  rw [usize_wadd, UScalar.wrapping_add_val_eq, hc, UScalar.size_def]
  have : (1#usize : Usize).val = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (by have := usize_big; omega)]

theorem widths_pos (i : Nat) (hi : i < 17) : 0 < widths.getD i 0 := by
  revert i; decide

theorem lenOf_close (done : List (List U8)) (cur : List U8) (i : Nat) :
    lenOf (done ++ [cur]) List.nil i = lenOf done cur i := by
  unfold lenOf
  by_cases h1 : i < done.length
  · simp [h1, Nat.lt_succ_of_lt h1, List.getElem_append_left h1]
  · by_cases h2 : i = done.length
    · subst h2; simp
    · have : ¬ i < done.length + 1 := by omega
      simp [h1, h2, this]

theorem slice_replicate {α : Type} (a : α) (n k : Nat) (h : k ≤ n) :
    (List.replicate n a).slice 0 k = List.replicate k a := by
  simp [List.slice, List.take_replicate, Nat.min_eq_left h]

theorem writer_end_section {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs x done cur) (hlt : done.length < 17)
    (h : Kernel.flat.writer.Writer.end_section wi si x = Result.ok (.Ok (), x')) :
    WriterAt abs x' (done ++ [cur]) List.nil := by
  have hc := hx.current
  unfold Kernel.flat.writer.Writer.end_section at h
  simp only [lift, Std.bind_ok] at h
  have hi := wsub_one hc
  generalize Usize.wrapping_sub x.current 1#usize = iv at h hi
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hlen
  have hlenv : len.val = cur.length % 2 ^ 64 := by
    have hd : (default : U64) = 0#u64 := rfl
    rw [← Result.ok_injective hlen, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hi, hd,
      hx.lens _ (by omega), lenOf_cur]
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hi2
  have hi2v : i2.val = widths.getD done.length 0 := by
    rw [← Result.ok_injective hi2, hi]; exact widths_val _ hlt
  obtain ⟨lv, hlv, h⟩ := bind_eq_ok h
  have hlvv := rem_val (by rw [hi2v]; exact Nat.pos_iff_ne_zero.mp (widths_pos _ hlt)) hlv
  split at h
  · rename_i hz
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v := rem_val (by decide) hi3
    try simp only [lift, Std.bind_ok] at h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    have hi5v := rem_val (by decide) hi5
    have h8 : (8#u64 : U64).val = 8 := rfl
    have hpad : i5.val = (8 - cur.length % 8) % 8 := by
      rw [hi5v, u64_wsub, UScalar.wrapping_sub_val_eq, hi3v, hlenv, h8, UScalar.size_def]
      have : (cur.length % 2 ^ 64) % 8 = cur.length % 8 := Nat.mod_mod_of_dvd _ (by decide)
      rw [this, show (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 from rfl]
      have hr : cur.length % 8 < 8 := Nat.mod_lt _ (by decide)
      generalize cur.length % 8 = r at hr ⊢
      have : (8 + (2 ^ 64 - r)) % 2 ^ 64 = 8 - r := by omega
      rw [this]
    have hcast : (UScalar.cast UScalarTy.Usize i5).val = (8 - cur.length % 8) % 8 := by
      rw [UScalar.cast_val_eq, hpad]
      exact Nat.mod_eq_of_lt (by have := usize_big; have : (8 - cur.length % 8) % 8 < 8 := Nat.mod_lt _ (by decide); omega)
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    rw [Array.index_SliceIndexRangeToUsizeSlice] at hsl
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hsl
    have hle : (8 - cur.length % 8) % 8 ≤ 7 := by
      have : (8 - cur.length % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
      omega
    split at hsl
    swap; · exact absurd hsl fail_ne_ok
    have hslv : sl.val = List.replicate ((8 - cur.length % 8) % 8) 0#u8 := by
      rw [← Result.ok_injective hsl, Slice.from_val, Array.val_to_slice, Array.repeat_val, hcast]
      exact slice_replicate _ _ _ (by rw [show (7#usize : Usize).val = 7 from rfl]; exact hle)
    obtain ⟨⟨r, t⟩, cw, h⟩ := bind_eq_ok h
    rcases r with u | e <;> simp only [uncurry_apply_pair] at h
    · have hx' := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at hx'
      subst hx'
      have ht := hs.write_all _ _ _ cw
      rw [hx.file, put_end (by rw [List.length_append, zeroHeader_length]), hslv] at ht
      refine ⟨?_, by simp; omega, fun _ => rfl, ?_, ?_, ?_⟩
      · show (Usize.wrapping_add x.current 1#usize).val = (done ++ [cur]).length + 1
        rw [wadd_one hc (by omega)]; simp
      · show abs t = _
        rw [ht, writerBody_close]
        simp [List.append_assoc, Nat.add_assoc]
      · intro i hi'
        show (x.lens.val.getD i 0#u64).val = _
        rw [hx.lens i hi', lenOf_close]
      · intro i hi'
        by_cases hd : i < done.length
        · rw [List.getElem_append_left hd]; exact hx.integral i hd
        · have hi'' : i = done.length := by simp at hi'; omega
          subst hi''
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rw [← hi2v, ← hlenv, ← hlvv, hz]; rfl
    · have hx' := Result.ok_injective h
      simp only [Prod.mk.injEq] at hx'
      exact nomatch hx'.1
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok


/-- The sections after `put` to section `id` opened it: the sections before it ended, those between
the open one and it empty. -/
def openAt (done : List (List U8)) (cur : List U8) (id : Nat) : List (List U8) × List U8 :=
  if done.length + 1 < id then (done ++ [cur] ++ List.replicate (id - done.length - 2) List.nil, List.nil)
  else (done, cur)

theorem openAt_le {done : List (List U8)} {cur : List U8} {id : Nat} (h : id ≤ done.length + 1) :
    openAt done cur id = (done, cur) := by
  simp [openAt]; omega

theorem openAt_step {done : List (List U8)} {cur : List U8} {id : Nat} (h : done.length + 1 < id) :
    openAt (done ++ [cur]) List.nil id = openAt done cur id := by
  unfold openAt
  by_cases h2 : done.length + 2 < id
  · simp only [List.length_append, List.length_singleton, show done.length + 1 + 1 < id by omega,
      ↓reduceIte, h, Prod.mk.injEq, and_true]
    rw [show id - done.length - 2 = (id - (done.length + 1) - 2) + 1 by omega, List.replicate_succ]
    simp
  · have h3 : id = done.length + 2 := by omega
    subst h3
    simp

theorem writer_put_loop {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs) (id : Usize)
    (hid : id.val ≤ 17) :
    ∀ (k : Nat) (x : Kernel.flat.writer.Writer W) s (done : List (List U8)) (cur : List U8),
      id.val - x.current.val = k → WriterAt abs x done cur → done.length + 1 ≤ id.val →
      Kernel.flat.writer.Writer.put_loop wi si x id = Result.ok s →
      match s with
      | .inl p => ∃ e, p.1 = .Err e
      | .inr y => WriterAt abs y (openAt done cur id.val).1 (openAt done cur id.val).2 := by
  intro k
  induction k with
  | zero =>
    intro x s done cur hk hx hle h
    rw [Kernel.flat.writer.Writer.put_loop.eq_def] at h
    have hc := hx.current
    have hnot : ¬ x.current < id := by
      intro hlt; have : x.current.val < id.val := hlt; omega
    simp only [hnot, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [openAt_le (by omega)]
    exact hx
  | succ k ih =>
    intro x s done cur hk hx hle h
    rw [Kernel.flat.writer.Writer.put_loop.eq_def] at h
    have hc := hx.current
    have hlt : x.current < id := by
      show x.current.val < id.val; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨r, x1⟩, c1, h⟩ := bind_eq_ok h
    rcases r with u | e <;> simp only [uncurry_apply_pair] at h
    · have hx1 := writer_end_section hs hx (by omega) c1
      have := ih x1 s (done ++ [cur]) List.nil (by rw [hx1.current]; simp; omega) hx1
        (by simp; omega) h
      rcases s with p | y
      · exact this
      · rwa [openAt_step (by omega)] at this
    · cases Result.ok_injective h
      exact ⟨e, rfl⟩

theorem openAt_length {done : List (List U8)} {cur : List U8} {id : Nat} (h : done.length + 1 ≤ id) :
    (openAt done cur id).1.length + 1 = id := by
  unfold openAt; split <;> simp <;> omega

theorem lenOf_append (done : List (List U8)) (cur bytes : List U8) (i : Nat) :
    lenOf done (cur ++ bytes) i =
      if i = done.length then (cur.length + bytes.length) % 2 ^ 64 else lenOf done cur i := by
  unfold lenOf
  by_cases h1 : i < done.length
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : i = done.length
    · subst h2; simp
    · simp [h1, h2]

theorem writer_put {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {bytes : Slice U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.put wi si x id bytes = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 17 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ bytes.val) := by
  have hc := hx.current
  unfold Kernel.flat.writer.Writer.put at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok
  rename_i hge
  split at h
  swap
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok
  rename_i hle
  have hge' : done.length + 1 ≤ id.val := by have : x.current.val ≤ id.val := hge; omega
  have hle' : id.val ≤ 17 := by have : id.val ≤ (Kernel.flat.SECTIONS).val := hle; simpa [Kernel.flat.SECTIONS] using this
  refine ⟨hge', hle', ?_⟩
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hloop := writer_put_loop hs id hle' _ x sm done cur rfl hx hge' hsm
  rcases sm with p | y
  · obtain ⟨e, he⟩ := hloop
    have := Result.ok_injective h
    rw [this] at he
    exact nomatch he
  have hy := hloop
  generalize hO : openAt done cur id.val = O at hy
  obtain ⟨done', cur'⟩ := O
  have hlen' : done'.length + 1 = id.val := by have := openAt_length (cur := cur) hge'; rw [hO] at this; exact this
  dsimp only at hy ⊢
  obtain ⟨⟨r, t⟩, cw, h⟩ := bind_eq_ok h
  rcases r with u | e <;> simp only [uncurry_apply_pair] at h
  swap
  · have := Result.ok_injective h; simp only [Prod.mk.injEq] at this; exact nomatch this.1
  simp only [lift, Std.bind_ok] at h
  have hyc := hy.current
  have hi := wsub_one (show id.val = done'.length + 1 by omega)
  generalize Usize.wrapping_sub id 1#usize = iv at h hi
  obtain ⟨old, hold, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hold
  have hd : (default : U64) = 0#u64 := rfl
  have holdv : old.val = cur'.length % 2 ^ 64 := by
    rw [← Result.ok_injective hold, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hi, hd,
      hy.lens _ (by omega), lenOf_cur]
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  have hx' := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at hx'
  subst hx'
  have ht := hs.write_all _ _ _ cw
  rw [hy.file, put_end (by rw [List.length_append, zeroHeader_length])] at ht
  have hclosed : done'.length ≠ 17 := by omega
  refine ⟨hyc, hy.le, fun h17 => absurd h17 hclosed, ?_, ?_, hy.integral⟩
  · show abs t = _
    rw [ht]
    simp [writerBody, List.append_assoc, Nat.add_assoc]
  · intro i hi17
    obtain ⟨a', ha', hav⟩ := spec_eq_ok (Array.update_spec y.lens iv
      (U64.wrapping_add old (UScalar.cast .U64 (Slice.len bytes)))
      (by have := y.lens.property; simp [Array.length]; omega))
    rw [ha] at ha'
    have hEq := Result.ok_injective ha'
    subst hEq
    show ((a.val.getD i 0#u64)).val = _
    rw [hav, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, lenOf_append]
    by_cases hii : i = done'.length
    · subst hii
      have h17 : y.lens.val.length = 17 := y.lens.property
      have hl : done'.length < y.lens.val.length := by omega
      simp only [hi, ↓reduceIte, hl, Option.getD_some]
      rw [u64_wadd, UScalar.wrapping_add_val_eq, holdv, UScalar.cast_val_eq, UScalar.size_def,
        Slice.len_val, show UScalarTy.U64.numBits = 64 from rfl, ← Nat.add_mod]
    · have hne : ¬ iv.val = i := by rw [hi]; exact Ne.symm hii
      simp only [hne, ↓reduceIte, hii]
      rw [← List.getD_eq_getElem?_getD]
      exact hy.lens i hi17


/-- The little-endian bytes of a word sequence, as `bytemuck::cast_slice` lays them out. -/
def leBytes32 (ws : List U32) : List U8 := ws.flatMap fun w => (core.num.U32.to_le_bytes w).val
def leBytes64 (ws : List U64) : List U8 := ws.flatMap fun w => (core.num.U64.to_le_bytes w).val

theorem cast32_val {words : Slice U32} {s : Slice U8}
    (h : bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U32.Insts.BytemuckPodPod)
      (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U8.Insts.BytemuckPodPod) words = Result.ok s) :
    s.val = leBytes32 words.val := by
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.u32ToBytes, KernelModel.FlatCast.encode,
    KernelModel.FlatCast.bounded] at h
  split at h
  · rename_i xs hxs
    split at hxs
    · cases hxs; cases Result.ok_injective h; rw [Slice.from_val]; rfl
    · cases hxs
  · exact absurd h fail_ne_ok

theorem cast64_val {words : Slice U64} {s : Slice U8}
    (h : bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U64.Insts.BytemuckPodPod)
      (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U8.Insts.BytemuckPodPod) words = Result.ok s) :
    s.val = leBytes64 words.val := by
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.u64ToBytes, KernelModel.FlatCast.encode,
    KernelModel.FlatCast.bounded] at h
  split at h
  · rename_i xs hxs
    split at hxs
    · cases hxs; cases Result.ok_injective h; rw [Slice.from_val]; rfl
    · cases hxs
  · exact absurd h fail_ne_ok

theorem writer_u32s {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {words : Slice U32} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 17 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ leBytes32 words.val) := by
  unfold Kernel.flat.writer.Writer.u32s at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  rw [← cast32_val hsb]
  exact writer_put hs hx h

theorem writer_u64s {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {words : Slice U64} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 17 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ leBytes64 words.val) := by
  unfold Kernel.flat.writer.Writer.u64s at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  rw [← cast64_val hsb]
  exact writer_put hs hx h

end Leap.Image
