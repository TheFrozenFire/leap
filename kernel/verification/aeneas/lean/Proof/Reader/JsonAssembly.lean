import Proof.Reader.JsonNumberReads
import Proof.Reader.JsonDepth

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The parser's existing items cover all linked and pending children, and fit in the consumed prefix. -/
def JsonBudget (doc : json.Document) (cursor : Nat) : Prop :=
  doc.items.val.length ≤ cursor ∧ doc.links.val.length + doc.stack.val.length ≤ doc.items.val.length

/-- A byte interval is the exact UTF-8 encoding of a complete declarative JSON value. -/
def JsonSpan (bytes : Slice U8) (start stop : Nat) (j : RecordJson) : Prop :=
  ∃ cs, bytes.val.slice start stop = jsonUtf8 cs ∧ JsonText cs j

/-- Pending array children have complete readings in stack order. -/
def JsonChildren (text : Str) (doc : json.Document) (ids : List U32) (js : List RecordJson) : Prop :=
  List.Forall₂ (fun id j => JsonValueReads ⟨text,doc,id⟩ j) ids js

/-- Pending object children consist of alternating string keys and complete values. -/
inductive JsonFields (text : Str) (doc : json.Document) : List U32 → List (String × RecordJson) → Prop
  | nil : JsonFields text doc [] []
  | cons {key value k j ids fs} : JsonValueReads ⟨text,doc,key⟩ (.string k) →
      JsonValueReads ⟨text,doc,value⟩ j → JsonFields text doc ids fs →
      JsonFields text doc (key :: value :: ids) ((k,j) :: fs)

/-- Appending whitespace preserves whitespace. -/
theorem json_space_append {a b : List Char} (ha : JsonSpace a) (hb : JsonSpace b) :
    JsonSpace (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ha c hc
  · exact hb c hc

/-- A complete JSON value admits additional leading whitespace. -/
theorem json_text_prepend {ws cs : List Char} {j : RecordJson} (hw : JsonSpace ws) (h : JsonText cs j) :
    JsonText (ws ++ cs) j := by
  cases h with
  | space hl ha hr =>
    simpa only [List.append_assoc] using JsonText.space (json_space_append hw hl) ha hr

/-- A complete JSON value admits additional trailing whitespace. -/
theorem json_text_append {ws cs : List Char} {j : RecordJson} (h : JsonText cs j) (hw : JsonSpace ws) :
    JsonText (cs ++ ws) j := by
  cases h with
  | space hl ha hr =>
    simpa only [List.append_assoc] using JsonText.space hl ha (json_space_append hr hw)

/-- An atom is a complete JSON value with empty surrounding whitespace. -/
theorem json_atom_text {cs : List Char} {j : RecordJson} (h : JsonAtom cs j) : JsonText cs j := by
  simpa using JsonText.space (l := []) (r := []) (by simp [JsonSpace]) h (by simp [JsonSpace])

/-- Additional leading whitespace belongs to the first array element or the empty contents. -/
theorem json_elements_prepend {ws cs : List Char} {js : List RecordJson}
    (hw : JsonSpace ws) (h : JsonElements cs js) : JsonElements (ws ++ cs) js := by
  cases h with
  | nil hs => exact .nil (json_space_append hw hs)
  | one hj => exact .one (json_text_prepend hw hj)
  | cons hj hr hn =>
    simpa only [List.append_assoc] using JsonElements.cons (json_text_prepend hw hj) hr hn

/-- Additional leading whitespace belongs to the first object key or the empty contents. -/
theorem json_members_prepend {ws cs : List Char} {fs : List (String × RecordJson)}
    (hw : JsonSpace ws) (h : JsonMembers cs fs) : JsonMembers (ws ++ cs) fs := by
  cases h with
  | nil hs => exact .nil (json_space_append hw hs)
  | one hk hv =>
    simpa only [List.append_assoc] using JsonMembers.one (json_text_prepend hw hk) hv
  | cons hk hv hr hn =>
    simpa only [List.append_assoc] using JsonMembers.cons (json_text_prepend hw hk) hv hr hn

/-- Pending array readings survive arena extension. -/
theorem json_children_arena {text : Str} {before after : json.Document} {ids js}
    (h : JsonChildren text before ids js) (he : JsonArenaExtends before after) :
    JsonChildren text after ids js := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (jsonValueReads_arena hv he) ih

/-- Pending object readings survive arena extension. -/
theorem json_fields_arena {text : Str} {before after : json.Document} {ids fs}
    (h : JsonFields text before ids fs) (he : JsonArenaExtends before after) :
    JsonFields text after ids fs := by
  induction h with
  | nil => exact .nil
  | cons hk hv _ ih => exact .cons (jsonValueReads_arena hk he) (jsonValueReads_arena hv he) ih

/-- Object fields occupy exactly two pending links each. -/
theorem json_fields_length {text doc ids fs} (h : JsonFields text doc ids fs) :
    ids.length = 2*fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons]; omega

/-- A contiguous array-link block reads every child in order. -/
theorem json_array_link_block {v : json.Value} {ids : List U32} {js : List RecordJson}
    (h : JsonChildren v.text v.doc ids js) :
    ∀ (before after : List U32), v.doc.links.val = before ++ ids ++ after →
      JsonArrayReads v before.length js := by
  induction h with
  | nil => intros; exact .nil
  | @cons id j ids js hv hr ih =>
    intro before after hl
    refine .cons ?_ hv ?_
    · rw [hl, List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · have hs := ih (before ++ [id]) after (by simpa only [List.append_assoc, List.singleton_append] using hl)
      simpa only [List.length_append, List.length_singleton] using hs

/-- A contiguous object-link block reads every key and value in order. -/
theorem json_object_link_block {v : json.Value} {ids : List U32} {fs : List (String × RecordJson)}
    (h : JsonFields v.text v.doc ids fs) :
    ∀ (before after : List U32), v.doc.links.val = before ++ ids ++ after →
      JsonObjectReads v before.length fs := by
  induction h with
  | nil => intros; exact .nil
  | @cons key value k j ids fs hk hv hr ih =>
    intro before after hl
    refine .cons ?_ ?_ hk hv ?_
    · rw [hl, List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · rw [hl, List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · have hs := ih (before ++ [key,value]) after (by simpa only [List.append_assoc, List.cons_append,
        List.nil_append] using hl)
      simpa only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] using hs

/-- Adjacent byte intervals concatenate exactly. -/
theorem json_interval_join (bytes : Slice U8) {start mid stop : Nat}
    (hl : start ≤ mid) (hr : mid ≤ stop) :
    bytes.val.slice start stop = bytes.val.slice start mid ++ bytes.val.slice mid stop := by
  simp only [List.slice]
  have he : stop-start = (mid-start)+(stop-mid) := by omega
  rw [he, List.take_add, List.drop_drop]
  have he : start+(mid-start) = mid := by omega
  rw [he]

/-- An ASCII interval is the UTF-8 encoding of its scalar interpretation. -/
theorem json_ascii_interval {bytes : Slice U8} {start stop : Nat}
    (h : ∀ c ∈ jsonAscii bytes start stop, c.toNat < 128) :
    bytes.val.slice start stop = jsonUtf8 (jsonAscii bytes start stop) := by
  apply (jsonUtf8_ascii _ ?_).symm
  intro b hb
  have hc := h (Char.ofNat b.val) (List.mem_map_of_mem hb)
  have hv : b.val.isValidChar := Or.inl (by have := b.hBounds; scalar_tac)
  have he : (Char.ofNat b.val).toNat = b.val := by
    simp only [Char.ofNat, dite_eq_left hv]
    rfl
  exact he ▸ hc

/-- Every character admitted as line whitespace is ASCII. -/
theorem json_space_ascii {cs : List Char} (h : JsonSpace cs) : ∀ c ∈ cs, c.toNat < 128 := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl <;> decide

/-- The generated whitespace scanner consumes an exact UTF-8 whitespace interval. -/
theorem json_whitespace_span {bytes : Slice U8} {start stop : Usize}
    (h : json.skip_whitespace bytes start = ok stop)
    (hb : start.val ≤ bytes.val.length) (hn : 10#u8 ∉ bytes.val) :
    start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      ∃ ws, bytes.val.slice start.val stop.val = jsonUtf8 ws ∧ JsonSpace ws := by
  obtain ⟨hl, hr, hw⟩ := json_whitespace_lexical h hb hn
  exact ⟨hl, hr, _, json_ascii_interval (json_space_ascii hw), hw⟩

/-- Successful parsing of a value preserves the pending stack and gives one complete new root. -/
def JsonValueResult (text : Str) (bytes : Slice U8) (before : json.Document) (start : Nat)
    (after : json.Document) (stop : Nat) (id : U32) : Prop :=
  start < stop ∧ stop ≤ bytes.val.length ∧ JsonBudget after stop ∧
    after.stack = before.stack ∧ JsonArenaExtends before after ∧
    after.links.val.length + after.stack.val.length + before.items.val.length + 1 ≤
      after.items.val.length + before.links.val.length + before.stack.val.length ∧
    ∃ j, JsonValueReads ⟨text,after,id⟩ j ∧ JsonSpan bytes start stop j

/-- A value parser contract covers arbitrary existing arenas and pending stacks. -/
def JsonValueContract (text : Str) (bytes : Slice U8)
    (f : json.Document → Slice U8 → Usize → Usize →
      Result ((core.result.Result U32 error_ast.Error) × json.Document × Usize)) : Prop :=
  ∀ before start depth id after stop,
    f before bytes start depth = ok (.Ok id,after,stop) →
    JsonBudget before start.val → start.val ≤ bytes.val.length →
    JsonValueResult text bytes before start.val after stop.val id

end

end Kernel.Proof.Reader
