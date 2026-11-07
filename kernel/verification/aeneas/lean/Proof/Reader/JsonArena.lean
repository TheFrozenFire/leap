import Proof.Reader.JsonDeterminism
import Proof.Reader.JsonAccessors
import Proof.Reader.JsonLiterals

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Extending an arena retains all existing items and links in order. -/
structure JsonArenaExtends (before after : json.Document) : Prop where
  items : before.items.val.IsPrefix after.items.val
  links : before.links.val.IsPrefix after.links.val

/-- Arena extension is reflexive. -/
theorem JsonArenaExtends.refl (doc : json.Document) : JsonArenaExtends doc doc :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

/-- Successive arena extensions retain the original arena. -/
theorem JsonArenaExtends.trans {a b c : json.Document}
    (hab : JsonArenaExtends a b) (hbc : JsonArenaExtends b c) : JsonArenaExtends a c :=
  ⟨hab.items.trans hbc.items, hab.links.trans hbc.links⟩

private theorem lookup_prefix {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (hp : xs.IsPrefix ys) (h : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨tail, rfl⟩ := hp
  have hb := (List.getElem?_eq_some_iff.mp h).1
  simpa only [List.getElem?_append_left hb] using h

private theorem arena_item {v : json.Value} {doc : json.Document} {item : json.Item}
    (he : JsonArenaExtends v.doc doc) (h : json.Value.item v = ok item) :
    json.Value.item {v with doc := doc} = ok item := by
  apply item_eq
  exact lookup_prefix he.items (itemAt_iff.mpr h)

/-- Complete JSON readings are preserved when items and links are appended; stack changes do not affect a reading. -/
theorem jsonValueReads_arena {v : json.Value} {j : RecordJson}
    (h : JsonValueReads v j) {doc : json.Document} (he : JsonArenaExtends v.doc doc) :
    JsonValueReads {v with doc := doc} j := by
  refine JsonValueReads.rec
    (motive_1 := fun v j _ => ∀ doc, JsonArenaExtends v.doc doc → JsonValueReads {v with doc := doc} j)
    (motive_2 := fun v first js _ => ∀ doc, JsonArenaExtends v.doc doc → JsonArrayReads {v with doc := doc} first js)
    (motive_3 := fun v first fs _ => ∀ doc, JsonArenaExtends v.doc doc → JsonObjectReads {v with doc := doc} first fs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h doc he
  · intro v hi doc he
    exact .null (arena_item he hi)
  · intro v b hi doc he
    have hitem := arena_item he (as_bool_item hi)
    exact .bool (by simp [json.Value.as_bool, hitem])
  · intro v start stop text hi ht hn doc he
    exact .number (arena_item he hi) ht hn
  · intro v cow text hi ht doc he
    obtain ⟨start, stop, escaped, hitem⟩ := as_str_item hi
    have hitem' := arena_item he hitem
    exact .string (by simpa only [json.Value.as_str, hitem, hitem', bind_ok] using hi) ht
  · intro v first len js hi hl hr ih doc he
    exact .array (arena_item he hi) hl (ih doc he)
  · intro v first len fs hi hl hr ih doc he
    exact .object (arena_item he hi) hl (ih doc he)
  · intro v first doc he
    exact .nil
  · intro v first id j js hlink hv hr ihv ihr doc he
    exact .cons (lookup_prefix he.links hlink) (ihv doc he) (ihr doc he)
  · intro v first doc he
    exact .nil
  · intro v first key value k j fs hk hv hkey hval hr ihk ihv ihr doc he
    exact .cons (lookup_prefix he.links hk) (lookup_prefix he.links hv)
      (ihk doc he) (ihv doc he) (ihr doc he)

/-- Appending an item extends the arena and leaves every earlier reading intact. -/
theorem json_push_extends {before after : json.Document} {item : json.Item} {id : U32}
    (hb : before.items.val.length < U32.max)
    (h : json.Document.push before item = ok (id, after)) : JsonArenaExtends before after := by
  obtain ⟨hi, hl, _, _⟩ := json_push_result hb h
  constructor
  · rw [hi]
    exact ⟨[item], rfl⟩
  · rw [hl]

end

end Kernel.Proof.Reader
