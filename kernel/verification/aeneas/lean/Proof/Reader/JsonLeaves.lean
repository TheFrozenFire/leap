import Proof.Reader.JsonContainers

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A single known byte occupies exactly its one-byte interval. -/
theorem json_byte_interval {bytes : Slice U8} {pos : Nat} {b : U8}
    (h : bytes.val[pos]? = some b) : bytes.val.slice pos (pos+1) = [b] := by
  simp only [List.slice, Nat.add_sub_cancel_left]
  have hd : (bytes.val.drop pos)[0]? = some b := by simpa using h
  cases he : bytes.val.drop pos with
  | nil => simp [he] at hd
  | cons x xs =>
    have hx : x = b := by simpa only [he, List.getElem?_cons_zero, Option.some.injEq] using hd
    simp [hx]

/-- Installing one leaf consumes one arena slot and preserves all earlier free roots. -/
theorem json_leaf_result {text : Str} {bytes : Slice U8} {before after : json.Document}
    {start stop : Nat} {id : U32} {item : json.Item} {j : RecordJson}
    (hsize : bytes.val.length < U32.max) (hb : JsonBudget before start)
    (hl : start < stop) (hr : stop ≤ bytes.val.length)
    (hp : json.Document.push before item = ok (id,after))
    (hj : JsonValueReads ⟨text,after,id⟩ j) (hs : JsonSpan bytes start stop j) :
    JsonValueResult text bytes before start after stop id := by
  have hi : before.items.val.length < U32.max := by have := hb.1; omega
  obtain ⟨hitems,hlinks,hstack,hindex⟩ := json_push_result hi hp
  refine ⟨hl,hr,?_,hstack,json_push_extends hi hp,?_,j,hj,hs⟩
  · simp only [JsonBudget,hitems,hlinks,hstack,List.length_append,List.length_singleton]
    obtain ⟨_,_⟩ := hb
    omega
  · simp only [hitems,hlinks,hstack,List.length_append,List.length_singleton]
    omega

/-- Leading whitespace extends a value span without changing arena accounting. -/
theorem json_value_prepend {text : Str} {bytes : Slice U8} {before after : json.Document}
    {start mid stop : Nat} {id : U32} {ws : List Char}
    (hl : start ≤ mid) (he : bytes.val.slice start mid = jsonUtf8 ws) (hw : JsonSpace ws)
    (h : JsonValueResult text bytes before mid after stop id) :
    JsonValueResult text bytes before start after stop id := by
  obtain ⟨hp,hr,hb,hs,ha,hbal,j,hj,cs,hcs,hg⟩ := h
  refine ⟨by omega,hr,hb,hs,ha,hbal,j,hj,ws++cs,?_,json_text_prepend hw hg⟩
  rw [json_interval_join bytes hl (by omega),he,hcs,jsonUtf8_append]

/-- A successful quoted string scan and installation establish the complete value contract. -/
theorem json_string_value_result {text : Str} {line : String} {bytes : Slice U8}
    {before after : json.Document} {cursor out : Usize} {start stop id : U32} {escaped : Bool}
    (htext : StrReads text line) (hbytes : bytes.val = text.val)
    (hsize : bytes.val.length < U32.max) (hcapacity : text.val.length ≤ Isize.max.toNat)
    (hb : JsonBudget before cursor.val) (hq : bytes.val[cursor.val]? = some 34#u8)
    (hscan : json.string bytes cursor = ok (.Ok (start,stop,escaped),out))
    (hp : json.Document.push before (.String start stop escaped) = ok (id,after)) :
    JsonValueResult text bytes before cursor.val after out.val id := by
  obtain ⟨hs,hle,ho,hr,hend,_⟩ := json_string_scan hsize hq hscan
  obtain ⟨source,decoded,cow,he,hg,hd,hcow⟩ := json_scanned_string htext hbytes hsize hcapacity hq hscan
  have hib : before.items.val.length < U32.max := by have := hb.1; omega
  obtain ⟨hi,_,_,hid⟩ := json_push_result hib hp
  have hitem : json.Value.item ⟨text,after,id⟩ = ok (.String start stop escaped) :=
    item_eq (by simp [ItemAt,hi,hid])
  apply json_leaf_result hsize hb (by omega) hr hp
  · exact .string (by simp only [json.Value.as_str,hitem,bind_ok,hd]) hcow
  · refine ⟨['"'] ++ source ++ ['"'],?_,json_atom_text (.string hg)⟩
    rw [json_interval_join bytes (by omega : cursor.val ≤ start.val) (by omega),
      json_interval_join bytes hle (by omega)]
    rw [he,hs,json_byte_interval hq,ho,json_byte_interval hend]
    simp only [jsonUtf8_append]
    rfl

/-- JSON number tokens contain at least one digit. -/
theorem json_number_nonempty {cs : List Char} (h : JsonNumber cs) : cs ≠ [] := by
  obtain ⟨sign,int,frac,exp,rfl,_,hi,_,_⟩ := h
  rcases hi with rfl | ⟨c,tail,rfl,_,_,_⟩ <;> simp

/-- A successful number scan and installation establish the complete value contract. -/
theorem json_number_value_result {text : Str} {bytes : Slice U8}
    {before after : json.Document} {cursor out : Usize} {start stop id : U32}
    (hbytes : bytes.val = text.val) (hsize : bytes.val.length < U32.max)
    (hb : JsonBudget before cursor.val) (hc : cursor.val ≤ bytes.val.length)
    (hscan : json.number bytes cursor = ok (.Ok (start,stop),out))
    (hp : json.Document.push before (.Number start stop) = ok (id,after)) :
    JsonValueResult text bytes before cursor.val after out.val id := by
  obtain ⟨hl,hr,_,_,hn⟩ := json_number_result hsize hc hscan
  have hne := json_number_nonempty hn
  have hprogress : cursor.val < out.val := by
    by_contra h
    have he : out.val = cursor.val := by omega
    simp [jsonAscii,List.slice,he] at hne
  have hib : before.items.val.length < U32.max := by have := hb.1; omega
  obtain ⟨hi,_,_,hid⟩ := json_push_result hib hp
  obtain ⟨hj,hg⟩ := json_scanned_number_reads hbytes hsize hc hscan
    (v := ⟨text,after,id⟩) (by simp [ItemAt,hi,hid])
  exact json_leaf_result hsize hb hprogress hr hp hj
    ⟨_,json_ascii_interval (json_number_ascii hn),json_atom_text hg⟩

/-- Literal scanning and installation establish the complete value contract. -/
theorem json_literal_value_result {text : Str} {bytes word : Slice U8}
    {before after : json.Document} {cursor out : Usize} {id : U32} {item : json.Item} {j : RecordJson}
    (hsize : bytes.val.length < U32.max) (hb : JsonBudget before cursor.val)
    (hc : cursor.val ≤ bytes.val.length) (hne : word.val.length > 0)
    (hi : (item = .Null ∧ j = .null) ∨ ∃ b, item = .Bool b ∧ j = .bool b)
    (hg : JsonAtom (word.val.map (fun b => Char.ofNat b.val)) j)
    (ha : ∀ b ∈ word.val, b.val < 128)
    (h : json.Document.literal before bytes cursor word item = ok (.Ok id,after,out)) :
    JsonValueResult text bytes before cursor.val after out.val id := by
  have hib : before.items.val.length < U32.max := by have := hb.1; omega
  obtain ⟨hl,hr,ho,he,hitems,hlinks,hstack,hid⟩ := json_literal_result hib h
  obtain ⟨hj,_⟩ := json_literal_reads hib hi hg h (text := text)
  refine ⟨by omega,hr,?_,hstack,?_,?_,_,hj,_,?_,json_atom_text hg⟩
  · simp only [JsonBudget,hitems,hlinks,hstack,List.length_append,List.length_singleton]
    obtain ⟨_,_⟩ := hb
    omega
  · exact ⟨⟨[item],hitems.symm⟩,by rw [hlinks]⟩
  · simp only [hitems,hlinks,hstack,List.length_append,List.length_singleton]; omega
  · rw [he]
    exact (jsonUtf8_ascii _ ha).symm

end
end Kernel.Proof.Reader
