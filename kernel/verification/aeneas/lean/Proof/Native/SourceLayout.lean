import Proof.Native.SourceTree
import Proof.Native.LineSequence
import Proof.Native.FixedLiterals
import Proof.Reader.NameStrings

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The unencoded character records in a fixed source tree. -/
def SourceTree.lines : SourceTree → List (List Char)
  | .record line => [line]
  | .append left right => left.lines ++ right.lines

/-- The exact number of ASCII bytes, including every terminating LF. -/
def SourceTree.byteCount : SourceTree → Nat
  | .record line => line.length + 1
  | .append left right => left.byteCount + right.byteCount

/-- Embedded reference records contain printable ASCII JSON. JSON escapes
represent all non-ASCII characters and control characters inside strings. -/
def SourceTree.printable : SourceTree → Bool
  | .record line => line.all fun c => decide (32 ≤ c.toNat ∧ c.toNat < 127)
  | .append left right => left.printable && right.printable

/-- Difference-list assembly preserves the original record order. -/
theorem SourceTree.charactersAux_lines (tree : SourceTree) (tail : List Char) :
    tree.charactersAux tail = (tree.lines.flatMap fun line => line ++ ['\n']) ++ tail := by
  induction tree generalizing tail with
  | record line => simp [charactersAux, lines, List.append_assoc]
  | append left right hl hr => simp [charactersAux, lines, hl, hr, List.flatMap_append, List.append_assoc]

/-- The tree's complete characters are its LF-terminated record sequence. -/
theorem SourceTree.characters_lines (tree : SourceTree) :
    tree.characters = tree.lines.flatMap (fun line => line ++ ['\n']) := by
  simp only [characters, charactersAux_lines, List.append_nil]

/-- Counting source characters does not require constructing UTF-8 arrays. -/
theorem SourceTree.characters_length (tree : SourceTree) :
    tree.characters.length = tree.byteCount := by
  have aux : ∀ tail, (tree.charactersAux tail).length = tree.byteCount + tail.length := by
    induction tree with
    | record line => intro tail; simp only [charactersAux, byteCount, List.length_append, List.length_cons]; omega
    | append left right hl hr => intro tail; simp [charactersAux, byteCount, hl, hr, Nat.add_assoc]
  simpa only [characters, List.length_nil, Nat.add_zero] using aux []

/-- A leaf record fits strictly inside the complete LF-terminated source. -/
theorem SourceTree.line_length_lt (tree : SourceTree) {line : List Char} (hm : line ∈ tree.lines) :
    line.length < tree.byteCount := by
  induction tree with
  | record text =>
    have he : line = text := by simpa only [lines, List.mem_singleton] using hm
    subst line
    exact Nat.lt_succ_self _
  | append left right hl hr =>
    rcases List.mem_append.mp hm with hm | hm
    · have := hl hm; simp only [byteCount]; omega
    · have := hr hm; simp only [byteCount]; omega

/-- The checked Boolean validation supplies each source record's character
bounds without trusting the certificate generator's ASCII assumption. -/
theorem SourceTree.printable_line {tree : SourceTree} (h : tree.printable = true)
    {line : List Char} (hm : line ∈ tree.lines) : ∀ c ∈ line, 32 ≤ c.toNat ∧ c.toNat < 127 := by
  induction tree with
  | record text =>
    have he : line = text := by simpa only [lines, List.mem_singleton] using hm
    subst line
    simpa only [printable, List.all_eq_true, decide_eq_true_eq] using h
  | append left right hl hr =>
    have hh : left.printable = true ∧ right.printable = true := by
      simpa only [printable, Bool.and_eq_true] using h
    rcases List.mem_append.mp hm with hm | hm
    · exact hl hh.1 hm
    · exact hr hh.2 hm

/-- Printable records and their LFs form an ASCII character sequence. -/
theorem SourceTree.printable_ascii {tree : SourceTree} (h : tree.printable = true) :
    ∀ c ∈ tree.characters, c.toNat < 128 := by
  rw [tree.characters_lines]
  intro c hc
  obtain ⟨line, hm, hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hc | hc
  · have := tree.printable_line h hm c hc; omega
  · have he : c = '\n' := by simpa only [List.mem_singleton] using hc
    subst c
    decide

/-- ASCII encoding has exactly one byte for each character. -/
theorem ascii_utf8_length {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 128) :
    (Reader.jsonUtf8 cs).length = cs.length := by
  unfold Reader.jsonUtf8
  rw [List.length_map]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
      simp only [String.utf8EncodeChar]
      simp only [show c.val.toNat ≤ 127 by exact Nat.le_of_lt_succ hc, ↓reduceIte]
      rfl
    simp only [List.flatMap_cons, he, List.singleton_append, List.length_cons]
    rw [ih (fun c hc => h c (by simp [hc]))]

/-- The exact UTF-8 size of an ASCII character list. -/
theorem ascii_string_size {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 128) :
    (String.ofList cs).toByteArray.size = cs.length := by
  rw [String.size_toByteArray, ← Reader.jsonUtf8_length]
  exact ascii_utf8_length h

/-- A bounded literal's Rust representation has its exact source denotation. -/
theorem bounded_literal_reads (s : String) (h : s.toByteArray.size ≤ U32.max) :
    Spec.StrReads (toStr s) s :=
  Reader.str_of_string_reads (FixedEval.runtime_string_eq s h)

/-- Kernel-checked literal encoding can be consumed as a linked byte list. -/
theorem bounded_literal_bytes {cs : List Char}
    (h : (String.ofList cs).toByteArray.size ≤ U32.max) :
    (toStr (String.ofList cs)).val = Reader.jsonUtf8 cs := by
  simpa only [String.toList_ofList] using Reader.strReads_utf8 (bounded_literal_reads _ h)

/-- Printable ASCII source characters encode to printable ASCII bytes. -/
theorem printable_utf8 {cs : List Char}
    (h : ∀ c ∈ cs, 32 ≤ c.toNat ∧ c.toNat < 127) :
    ∀ b ∈ Reader.jsonUtf8 cs, 32 ≤ b.val ∧ b.val < 127 := by
  intro b hb
  obtain ⟨raw, hm, rfl⟩ := List.mem_map.mp hb
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
  have hc := h c hc
  have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
    simp only [String.utf8EncodeChar]
    simp only [show c.val.toNat ≤ 127 by change c.toNat ≤ 127; omega, ↓reduceIte]
    rfl
  rw [he] at hm
  obtain rfl := List.mem_singleton.mp hm
  simpa only [U8.ofNatCore_val_eq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (show c.toNat < 256 by omega)] using hc

/-- Every leaf's encoded string fits whenever its complete fixed source fits. -/
theorem SourceTree.line_fits {tree : SourceTree} (h : tree.printable = true)
    (hb : tree.byteCount ≤ 4294967295) {line : List Char} (hm : line ∈ tree.lines) :
    (String.ofList line).toByteArray.size ≤ U32.max := by
  apply FixedEval.string_bound _ line.length
  · have := tree.line_length_lt hm
    omega
  · apply ascii_string_size
    intro c hc
    have := tree.printable_line h hm c hc
    omega

/-- The fixed records in the exact Rust string representation. -/
def SourceTree.rustLines (tree : SourceTree) : List Str :=
  tree.lines.map fun cs => toStr (String.ofList cs)

/-- Checked printable character data supplies the native scanner's byte
conditions, including exclusion of literal LF and CR inside each record. -/
theorem SourceTree.rustLines_valid {tree : SourceTree} (h : tree.printable = true)
    (hb : tree.byteCount ≤ 4294967295) :
    ∀ line ∈ tree.rustLines, FixedRecordText line := by
  intro line hm
  obtain ⟨cs, hc, rfl⟩ := List.mem_map.mp hm
  have hbytes := bounded_literal_bytes (tree.line_fits h hb hc)
  have hp := printable_utf8 (tree.printable_line h hc)
  refine ⟨?_, ?_, ?_⟩
  · intro b hm
    rw [hbytes] at hm
    have := hp b hm
    omega
  · intro hm
    rw [hbytes] at hm
    have := hp 10#u8 hm
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  · intro hm
    rw [hbytes] at hm
    have := hp 13#u8 hm
    simp only [UScalar.ofNatCore_val_eq] at this
    omega

/-- Concatenating the checked Rust record encodings reproduces the original
character sequence's encoding, with every terminating LF retained. -/
theorem recordBytes_literals (lines : List (List Char))
    (h : ∀ cs ∈ lines, (String.ofList cs).toByteArray.size ≤ U32.max) :
    recordBytes (lines.map fun cs => toStr (String.ofList cs)) =
      Reader.jsonUtf8 (lines.flatMap fun cs => cs ++ ['\n']) := by
  induction lines with
  | nil => rfl
  | cons cs lines ih =>
    have hbytes := bounded_literal_bytes (h cs (by simp))
    have htail := ih (fun cs hc => h cs (by simp [hc]))
    simp only [recordBytes, List.map_cons, List.flatMap_cons, Reader.jsonUtf8_append,
      hbytes, List.append_assoc] at *
    have hlf : Reader.jsonUtf8 ['\n'] = [10#u8] := by rfl
    rw [hlf]
    exact congrArg (Reader.jsonUtf8 cs ++ ·) (congrArg (10#u8 :: ·) htail)

/-- The complete bounded source literal encodes exactly the checked record
sequence. This uses generic UTF-8 lemmas and never expands a large array. -/
theorem SourceTree.rustLines_bytes {tree : SourceTree} (h : tree.printable = true)
    (hb : tree.byteCount ≤ 4294967295) :
    (toStr tree.text).val = recordBytes tree.rustLines := by
  have hfit : tree.text.toByteArray.size ≤ U32.max := by
    apply FixedEval.string_bound _ tree.byteCount hb
    exact (ascii_string_size (tree.printable_ascii h)).trans tree.characters_length
  rw [SourceTree.text, bounded_literal_bytes hfit]
  rw [rustLines, recordBytes_literals _ (fun cs hc => tree.line_fits h hb hc)]
  rw [tree.characters_lines]

/-- Exact embedded source, checked ASCII text, and checked record transitions
prove the generated loader's private-map result. The source decomposition and
scanner evidence are discharged by this theorem; only actual record updates
remain in the fixed transition certificate. -/
theorem fixed_load_of_tree {version : ReferenceVersion} (source : FixedSource version)
    (h : source.tree.printable = true) (hb : source.tree.byteCount ≤ 4294967294)
    {after : native.Reference} {input : parse.Input}
    (hinput : parse.Input.new FixedData.threads = ok input)
    (records : FixedRecordTrace source.tree.rustLines (FixedData.initial input) after) :
    native.Reference.load version.source = ok after := by
  rw [source.exactBytes]
  have hb' : source.tree.byteCount ≤ 4294967295 := by omega
  have hbytes := source.tree.rustLines_bytes h hb'
  have hsize : (toStr source.tree.text).val.length < Usize.max := by
    have hcount : (toStr source.tree.text).val.length = source.tree.byteCount := by
      have hfit : source.tree.text.toByteArray.size ≤ U32.max := by
        apply FixedEval.string_bound _ source.tree.byteCount hb'
        exact (ascii_string_size (source.tree.printable_ascii h)).trans source.tree.characters_length
      rw [SourceTree.text, bounded_literal_bytes hfit, ascii_utf8_length (source.tree.printable_ascii h)]
      exact source.tree.characters_length
    rw [hcount]
    have hmax := FixedEval.portable_bound (n := 4294967295) (by decide)
    omega
  apply fixed_load_of_records hinput (by
    unfold core.str.Str.as_bytes
    congr 1
    apply (Slice.eq_iff _ _).mpr
    simp only [Slice.from_val])
    (fixed_layout _ _ hsize (source.tree.rustLines_valid h hb') hbytes) records

end Kernel.Proof.Native
