import Proof.Reader.JsonDecode
import Proof.Reader.JsonArena

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem digits_ascii {cs : List Char} (h : ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') :
    ∀ c ∈ cs, c.toNat < 128 := by
  intro c hc
  obtain ⟨hl, hr⟩ := h c hc
  change 48 ≤ c.toNat at hl
  change c.toNat ≤ 57 at hr
  omega

/-- Every source character in a JSON number is ASCII. -/
theorem json_number_ascii {cs : List Char} (h : JsonNumber cs) : ∀ c ∈ cs, c.toNat < 128 := by
  obtain ⟨sign, int, frac, exp, rfl, hsign, hint, hfrac, hexp⟩ := h
  have hs : ∀ c ∈ sign, c.toNat < 128 := by rcases hsign with rfl | rfl <;> simp
  have hi : ∀ c ∈ int, c.toNat < 128 := by
    rcases hint with rfl | ⟨c,tail,rfl,hl,hr,ht⟩
    · simp
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · change d.toNat ≤ 57 at hr; omega
      · exact digits_ascii ht d hd
  have hf : ∀ c ∈ frac, c.toNat < 128 := by
    rcases hfrac with rfl | ⟨ds,rfl,hd⟩
    · simp
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact digits_ascii hd.2 c hc
  have he : ∀ c ∈ exp, c.toNat < 128 := by
    rcases hexp with rfl | ⟨e,s,ds,rfl,he,hs,hd⟩
    · simp
    · intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · rcases he with rfl | rfl <;> decide
      · rcases hs with rfl | rfl | rfl <;> simp only [List.not_mem_nil, List.mem_singleton] at hc
        all_goals subst c; decide
      · exact digits_ascii hd.2 c hc
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact hs c hc
  · exact hi c hc
  · exact hf c hc
  · exact he c hc

/-- The native byte extraction of a string agrees with the parser's byte interval. -/
theorem json_strBytes_interval (text : Str) (start stop : Nat) :
    (strBytes text).extract start stop =
      ⟨((text.val.slice start stop).map (fun b => UInt8.ofNat b.val)).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [strBytes, ByteArray.data_extract, Array.toList_extract, List.toList_toArray,
    List.extract_eq_take_drop, ← List.map_drop, ← List.map_take, List.slice]

/-- An ASCII number token has exactly its declarative spelling as its UTF-8 reading. -/
theorem json_number_spelling {bytes : Slice U8} {text : Str} {start stop : Nat}
    (hbytes : bytes.val = text.val) (hnum : JsonNumber (jsonAscii bytes start stop)) :
    bytes.val.slice start stop = jsonUtf8 (jsonAscii bytes start stop) ∧
      String.fromUTF8? ((strBytes text).extract start stop) =
        some (String.ofList (jsonAscii bytes start stop)) := by
  have ha : ∀ b ∈ bytes.val.slice start stop, b.val < 128 := by
    intro b hb
    have hc := json_number_ascii hnum (Char.ofNat b.val) (List.mem_map_of_mem hb)
    have hv : b.val.isValidChar := Or.inl (by have := b.hBounds; scalar_tac)
    have he : (Char.ofNat b.val).toNat = b.val := by
      simp only [Char.ofNat, dite_eq_left hv]
      rfl
    exact he ▸ hc
  refine ⟨(jsonUtf8_ascii _ ha).symm, ?_⟩
  rw [json_strBytes_interval, ← hbytes, ← json_ascii_encoding _ ha]
  rw [← String.toByteArray_ofList]
  unfold String.fromUTF8?
  split
  · congr 1
  · rename_i hn
    exact (hn (String.ofList (jsonAscii bytes start stop)).isValidUTF8).elim

/-- A number item installed from a successful scan reads exactly the number's complete source spelling. -/
theorem json_scanned_number_reads {v : json.Value} {bytes : Slice U8} {cursor out : Usize}
    {start stop : U32}
    (hbytes : bytes.val = v.text.val) (hsize : bytes.val.length < U32.max)
    (hcursor : cursor.val ≤ bytes.val.length)
    (hscan : json.number bytes cursor = ok (.Ok (start,stop),out))
    (hitem : ItemAt v (.Number start stop)) :
    JsonValueReads v (.number (String.ofList (jsonAscii bytes cursor.val out.val))) ∧
      JsonAtom (jsonAscii bytes cursor.val out.val)
        (.number (String.ofList (jsonAscii bytes cursor.val out.val))) := by
  obtain ⟨_, _, hs, he, hn⟩ := json_number_result hsize hcursor hscan
  obtain ⟨_, hr⟩ := json_number_spelling hbytes hn
  refine ⟨.number (item_eq hitem) ?_ ?_, .number hn⟩
  · simpa only [hs, he] using hr
  · simpa only [String.toList_ofList] using hn

end

end Kernel.Proof.Reader
