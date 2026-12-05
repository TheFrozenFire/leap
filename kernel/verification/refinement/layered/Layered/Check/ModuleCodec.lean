import Kernel.Funs
import LeapRefinement.EndStatement.ModuleWire
import LeapRefinement.Models.Host

/-! # Section reader fields at their actual cursor -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

def remainingBytes (r : parse.artifact.wire.Reader) : WireBytes :=
  r.remaining.val.map fun b => UInt8.ofNat b.val

/-- A successful slice lookup selects the head of the suffix at its index. -/
private theorem slice_drop_head {α : Type} {xs : Slice α} {i : Usize} {item : α}
    (read : Slice.index_usize xs i = ok item) :
    xs.val.drop i.val = item :: xs.val.drop (i.val + 1) := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at read
  cases occurrence : xs.val[i.val]? with
  | none => simp [occurrence] at read
  | some selected =>
    simp only [occurrence] at read
    cases Result.ok_injective read
    obtain ⟨within, found⟩ := List.getElem?_eq_some_iff.mp occurrence
    rw [List.drop_eq_getElem_cons within, found]

/-- A successful byte read returns the requested prefix and keeps its complementary suffix. -/
theorem bytes_split {reader tail : parse.artifact.wire.Reader} {len : Usize} {field : Slice U8}
    (call : parse.artifact.wire.Reader.bytes reader len = ok (.Ok field, tail)) :
    len.val ≤ reader.remaining.val.length ∧
    field.val = reader.remaining.val.take len.val ∧
    tail.remaining.val = reader.remaining.val.drop len.val := by
  by_cases truncated : len > Slice.len reader.remaining
  · simp only [parse.artifact.wire.Reader.bytes, ite_eq_left truncated] at call
    obtain ⟨_, _, rejected⟩ := bind_eq_ok call
    have impossible := congrArg Prod.fst (Result.ok_injective rejected)
    cases impossible
  · simp only [parse.artifact.wire.Reader.bytes, ite_eq_right truncated] at call
    obtain ⟨head, foundPrefix, call⟩ := bind_eq_ok call
    obtain ⟨suffix, foundSuffix, call⟩ := bind_eq_ok call
    have returned := Result.ok_injective call
    have prefixEq : head = field := by
      have same := congrArg Prod.fst returned
      injection same
    have suffixEq : suffix = tail.remaining :=
      congrArg (fun out => out.2.remaining) returned
    change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = ok head at foundPrefix
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at foundPrefix
    have prefixSpec : len.val ≤ reader.remaining.val.length ∧
        head.val = reader.remaining.val.take len.val := by
      split at foundPrefix
      · rename_i bounded
        cases Result.ok_injective foundPrefix
        exact ⟨by scalar_tac, by simp [Slice.from_val, List.slice]⟩
      · simp at foundPrefix
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = ok suffix at foundSuffix
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at foundSuffix
    have suffixSpec : suffix.val = reader.remaining.val.drop len.val := by
      split at foundSuffix
      · cases Result.ok_injective foundSuffix
        exact Slice.getElem!_val_drop _ _
      · simp at foundSuffix
    exact ⟨prefixSpec.1, prefixEq ▸ prefixSpec.2, suffixEq ▸ suffixSpec⟩

theorem reader_bytes_fields {r r' : parse.artifact.wire.Reader} {len : Usize} {field : Slice U8}
    (h : parse.artifact.wire.Reader.bytes r len = ok (.Ok field, r')) :
    reads (takeBytes len.val) (remainingBytes r) (field.val.map fun b => UInt8.ofNat b.val)
      (remainingBytes r') := by
  obtain ⟨bound, hField, hRest⟩ := bytes_split h
  simp [reads, takeBytes, remainingBytes, bound, hField, hRest, List.map_take, List.map_drop]

private theorem fromLEBytes_value (bytes : List (BitVec 8)) :
    (BitVec.fromLEBytes bytes).toNat = bytes.foldr (fun b n => b.toNat + 256 * n) 0 := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    have width : 8 * bytes.length + 8 ≤ 8 * (b :: bytes).length := by simp [Nat.mul_add]
    rw [BitVec.fromLEBytes, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
      BitVec.toNat_setWidth_of_le width, BitVec.toNat_append_eq_mul_add, ih]
    simp [Nat.add_comm, Nat.mul_comm]

private theorem word_value (bytes : Array U8 4#usize) :
    (core.num.U32.from_le_bytes bytes).val =
      leValue (bytes.val.map fun b => UInt8.ofNat b.val) := by
  change ((BitVec.fromLEBytes (bytes.val.map U8.bv)).cast (by simp) : BitVec 32).toNat = _
  rw [BitVec.toNat_cast, fromLEBytes_value]
  simp only [leValue, List.foldr_map]
  congr 1
  funext b n
  have h : b.val < 256 := b.bv.isLt
  simp [Nat.mod_eq_of_lt h]

theorem reader_u32_fields {r r' : parse.artifact.wire.Reader} {word : U32}
    (h : parse.artifact.wire.Reader.u32 r = ok (.Ok word, r')) :
    reads readU32 (remainingBytes r) word.val (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.u32 at h
  obtain ⟨⟨result, tail⟩, hBytes, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok field =>
    obtain ⟨b₀, hb₀, h⟩ := bind_eq_ok h
    obtain ⟨b₁, hb₁, h⟩ := bind_eq_ok h
    obtain ⟨b₂, hb₂, h⟩ := bind_eq_ok h
    obtain ⟨b₃, hb₃, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨hWord, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases core.result.Result.Ok.inj hWord
    obtain ⟨bound, hField, _⟩ := bytes_split hBytes
    have length : field.val.length = 4 := by
      rw [hField, List.length_take, Nat.min_eq_left bound]
      rfl
    have h₀ : field.val = b₀ :: field.val.drop 1 := by
      simpa using slice_drop_head hb₀
    have h₁ : field.val.drop 1 = b₁ :: field.val.drop 2 := slice_drop_head hb₁
    have h₂ : field.val.drop 2 = b₂ :: field.val.drop 3 := slice_drop_head hb₂
    have h₃ : field.val.drop 3 = b₃ :: field.val.drop 4 := slice_drop_head hb₃
    have items : field.val = [b₀, b₁, b₂, b₃] := by
      rw [h₀, h₁, h₂, h₃, List.drop_eq_nil_of_le length.le]
    have hTake := reader_bytes_fields hBytes
    change takeBytes 4 (remainingBytes r) = some (_, remainingBytes tail) at hTake
    unfold reads readU32
    simp [hTake, items, word_value, Array.make_val]

theorem reader_row_fields {r r' : parse.artifact.wire.Reader} {v : parse.artifact.wire.Row}
    (h : parse.artifact.wire.Reader.row r = ok (.Ok v, r')) :
    reads readRawRow (remainingBytes r) (v.slot.val, v.index.val) (remainingBytes r') := by
  unfold parse.artifact.wire.Reader.row at h
  obtain ⟨⟨first, middle⟩, hFirst, h⟩ := bind_eq_ok h
  cases first with
  | Err _ => cases Result.ok_injective h
  | Ok slot =>
    obtain ⟨⟨second, tail⟩, hSecond, h⟩ := bind_eq_ok h
    cases second with
    | Err _ => cases Result.ok_injective h
    | Ok index =>
      obtain ⟨hRow, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hRow
      have hSlot := reader_u32_fields hFirst
      have hIndex := reader_u32_fields hSecond
      simp only [reads] at hSlot hIndex
      change (do
        let (s, mid) ← readU32 (remainingBytes r)
        let (i, rest) ← readU32 mid
        pure ((s, i), rest)) = _
      simp [hSlot, hIndex]

theorem append_bytes {before after : alloc.vec.Vec U8} {payload : Slice U8}
    (extended : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 before payload = ok after) :
    after.val = before.val ++ payload.val := by
  unfold alloc.vec.Vec.extend_from_slice at extended
  split at extended
  · obtain ⟨_, copied, extended⟩ := bind_eq_ok extended
    have clone := List.clone_spec (clone := core.clone.CloneU8.clone)
      (l := payload.val) (by intros; rfl)
    rw [copied, WP.spec_ok] at clone
    cases Result.ok_injective extended
    simp only [alloc.vec.Vec.from_val, clone.1]
  · simp at extended

theorem write_u32_bytes {before after : parse.artifact.wire.Writer} {word : U32}
    (call : parse.artifact.wire.Writer.u32 before word = ok after) :
    after.bytes.val = before.bytes.val ++ (core.num.U32.to_le_bytes word).val := by
  simp only [parse.artifact.wire.Writer.u32, lift, Aeneas.Std.bind_ok] at call
  obtain ⟨_, extended, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [Array.to_slice, Slice.from_val] using append_bytes extended

/-- A row appends two consecutive little-endian words. -/
theorem write_row_bytes {before after : parse.artifact.wire.Writer} {row : parse.artifact.wire.Row}
    (call : before.row row = ok after) :
    after.bytes.val = before.bytes.val ++ ((core.num.U32.to_le_bytes row.slot).val ++
      (core.num.U32.to_le_bytes row.index).val) := by
  unfold parse.artifact.wire.Writer.row at call
  obtain ⟨middle, slot, index⟩ := bind_eq_ok call
  rw [write_u32_bytes index, write_u32_bytes slot, List.append_assoc]

private theorem canonical_word_value (word : U32) :
    leValue ((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val) = word.val := by
  let encoded := core.num.U32.to_le_bytes word
  have readback : core.num.U32.from_le_bytes encoded = word := by
    apply U32.bv_eq_imp_eq
    have octets : List.map U8.bv encoded.val = word.bv.toLEBytes := by
      simp only [encoded, core.num.U32.to_le_bytes, Aeneas.Std.Array.from_val, List.map_map]
      change List.map id _ = _
      exact List.map_id _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.fromLEBytes (List.map U8.bv encoded.val)).toNat = word.bv.toNat
    rw [octets, BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0), BitVec.toNat_cast]
  exact (word_value encoded).symm.trans (congrArg UScalar.val readback)

private theorem canonical_word_reads (word : U32) (suffix : WireBytes) :
    reads readU32 (((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val) ++ suffix)
      word.val suffix := by
  let bytes := (core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val
  have length : bytes.length = 4 := by simp [bytes]
  have bound : 4 ≤ (bytes ++ suffix).length := by simp [length]
  change readU32 (bytes ++ suffix) = _
  unfold readU32 takeBytes
  simp only [bound, ↓reduceIte]
  rw [← length, List.take_left, List.drop_left]
  simp [bytes, canonical_word_value]

def writerBytes (w : parse.artifact.wire.Writer) : WireBytes :=
  w.bytes.val.map fun b => UInt8.ofNat b.val

theorem writer_row_fields {w w' : parse.artifact.wire.Writer} {row : parse.artifact.wire.Row}
    (h : parse.artifact.wire.Writer.row w row = ok w') (suffix : WireBytes) :
    reads readRawRow ((writerBytes w').drop (writerBytes w).length ++ suffix)
      (row.slot.val, row.index.val) suffix := by
  simp only [writerBytes, write_row_bytes h, List.map_append, List.drop_left, List.append_assoc]
  let indexBytes := (core.num.U32.to_le_bytes row.index).val.map fun b => UInt8.ofNat b.val
  have hSlot := canonical_word_reads row.slot (indexBytes ++ suffix)
  have hIndex := canonical_word_reads row.index suffix
  simp only [reads] at hSlot hIndex
  change (do
    let (slot, mid) ← readU32
      (((core.num.U32.to_le_bytes row.slot).val.map fun (b : U8) => UInt8.ofNat b.val) ++ (indexBytes ++ suffix))
    let (index, rest) ← readU32 mid
    pure ((slot, index), rest)) = _
  simp [hSlot, hIndex, indexBytes]

end Layered.Check.ModuleCodec
