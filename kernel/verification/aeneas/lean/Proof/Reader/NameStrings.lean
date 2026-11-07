import Proof.Reader.NameParent
import Proof.Reader.JsonUtf8Boundaries

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxRecDepth 4096

/-- A Rust string slice carries a valid structural string component. -/
def StrReadable (bytes : Str) : Prop := ∃ text, StrReads bytes text

private theorem byte_list_loop (bytes : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · next hi =>
    rw [byte_list_loop bytes (i + 1)]
    have hd : bytes.data.toList.drop i = bytes.get! i :: bytes.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < bytes.data.toList.length by simpa using hi)]
      simp [ByteArray.get!, hi]
    simp [List.reverse_cons, List.append_assoc, hd]
  · next hi =>
    have he : bytes.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)
    simp [he]
termination_by bytes.size - i

private theorem bytes_to_list_array (bytes : ByteArray) :
    (⟨bytes.toList.toArray⟩ : ByteArray) = bytes := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa [ByteArray.toList] using byte_list_loop bytes 0 []

/-- Encoding a Lean string yields precisely that UTF-8 string. -/
theorem str_of_string_reads {text : String} {bytes : Str}
    (h : StdModel.strOfString text = ok bytes) : StrReads bytes text := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    apply strReads_iff_bytes.mpr
    simpa [strBytes, List.map_map, Function.comp_def] using bytes_to_list_array text.toByteArray
  · simp at h

/-- Rust string literals have valid UTF-8 even outside the literal conversion's size domain. -/
theorem literal_readable (text : String) : StrReadable (toStr text) := by
  unfold StrReadable toStr
  by_cases hb : text.toByteArray.size ≤ U32.max
  · simp only [hb, ↓reduceDIte]
    refine ⟨text, strReads_iff_bytes.mpr ?_⟩
    have roundtrip (x : UInt8) : UInt8.ofNat ↑(x.toBitVec#uscalar : U8) = x := by
      change UInt8.ofNat x.toNat = x
      simp
    simpa [toStrOfLe, strBytes, List.map_map, Function.comp_def, roundtrip] using bytes_to_list_array text.toByteArray
  · simp only [hb, ↓reduceDIte]
    exact ⟨"", strReads_iff_bytes.mpr rfl⟩

private theorem char_byte_bound (c : Char) (b : UInt8) (h : b ∈ String.utf8EncodeChar c) :
    b.toNat < 248 := by
  unfold String.utf8EncodeChar at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst b
    simp only [UInt8.toNat_ofNat']
    omega
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega

private theorem string_byte_bound (text : String) (i : Nat) (hi : i < text.toByteArray.size) :
    text.toByteArray[i].toNat < 248 := by
  have hall (cs : List Char) : ∀ b ∈ cs.flatMap String.utf8EncodeChar, b.toNat < 248 := by
    intro b hb
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hb
    exact char_byte_bound c b hc
  have he : text.toByteArray = text.toList.utf8Encode := by simp
  simp only [he, List.utf8Encode, List.getElem_toByteArray]
  exact hall _ _ (List.getElem_mem _)

/-- A successful UTF-8 model boundary test identifies a mathematical string boundary. -/
theorem readable_boundary {bytes : Str} {text : String} (hr : StrReads bytes text) (i : Nat)
    (h : StdModel.charBoundary bytes i = true) : (⟨i⟩ : String.Pos.Raw).IsValid text := by
  unfold StdModel.charBoundary at h
  split at h
  · apply String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr
    exact Or.inl (by ext; simpa [strReads_length hr] using (by assumption : i = bytes.val.length))
  · cases hb : bytes.val[i]? with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, decide_eq_true_eq] at h
      have hi := (List.getElem?_eq_some_iff.mp hb).1
      have hlt : (⟨i⟩ : String.Pos.Raw) < text.rawEndPos := by
        simpa only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos, strReads_length hr] using hi
      have hn : text.getUTF8Byte ⟨i⟩ hlt = UInt8.ofNat b.val := by
        simp only [String.getUTF8Byte, ← strReads_iff_bytes.mp hr, strBytes,
          ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_map,
          (List.getElem?_eq_some_iff.mp hb).2]
      apply String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr
      refine Or.inr ⟨hlt, ?_⟩
      have hbnd := string_byte_bound text i (by simpa only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos, String.size_toByteArray] using hlt)
      change (text.getUTF8Byte ⟨i⟩ hlt).toNat < 248 at hbnd
      rw [hn] at hbnd ⊢
      have hx : (UInt8.ofNat b.val).toNat = b.val := by
        simp only [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := b.hmax; scalar_tac)
      have all : ∀ n : Fin 248, (n.val < 128 ∨ 192 ≤ n.val) → (UInt8.ofNat n.val).IsUTF8FirstByte := by decide
      exact all ⟨b.val, by simpa [hx] using hbnd⟩ h

/-- Successful string indexing preserves valid UTF-8 at the model's checked boundaries. -/
theorem str_index_readable {bytes out : Str} {range : core.ops.range.Range Usize}
    (hr : StrReadable bytes)
    (h : Str.Insts.CoreOpsIndexIndex.index
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr bytes range = ok out) :
    StrReadable out := by
  obtain ⟨text, ht⟩ := hr
  change core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index range bytes = ok out at h
  unfold core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index StdModel.strGet at h
  split at h
  · next hb =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply (show (strBytes _).IsValidUTF8 → StrReadable _ from fun hv =>
      ⟨String.fromUTF8 _ hv, strReads_iff_bytes.mpr rfl⟩)
    rw [strBytes_slice bytes range.start.val range.end.val hb.2.1, strReads_iff_bytes.mp ht]
    apply (String.Pos.Raw.isValidUTF8_extract_iff ⟨range.start.val⟩ ⟨range.end.val⟩ hb.1 ?_).mpr
    · exact Or.inr ⟨readable_boundary ht _ hb.2.2.1, readable_boundary ht _ hb.2.2.2⟩
    · simpa only [String.Pos.Raw.le_iff, String.byteIdx_rawEndPos, strReads_length ht] using hb.2.1
  · simp at h

end
end Kernel.Proof.Reader
