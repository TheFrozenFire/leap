import Proof.Reader.NameListSource

open Aeneas Aeneas.Std Result
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A list of pointwise successful name resolutions gives the exact ordered array resolution. -/
theorem name_resolutions_mapM {tables : RecordTables} {js : List RecordJson} {names : List ConLeche.Name}
    (h : List.Forall₂ (fun j n => j.nat >>= tables.names = some n) js names) :
    js.mapM (fun j => j.nat >>= tables.names) = some names := by
  induction h with
  | nil => rfl
  | @cons j n js names h _ ih =>
    change j.nat.bind tables.names = some n at h
    simp only [List.mapM_cons]
    change ((j.nat.bind tables.names).bind fun n =>
      (js.mapM (fun j => j.nat >>= tables.names)).bind fun ns => some (n :: ns)) = some (n :: names)
    rw [h, ih]
    rfl

/-- JSON object members retain the complete spelling of every field. -/
inductive FieldSpellings : List (String × List Char × RecordJson) → Prop
  | nil : FieldSpellings []
  | cons {key chars value tail} : JsonText chars value → FieldSpellings tail →
      FieldSpellings ((key,chars,value) :: tail)

/-- Quoted field keys used by declaration records are plain JSON strings. -/
def PlainKey (key : String) : Prop := ∀ c ∈ key.toList, 32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\'

/-- A declaration field contributes its quoted key and its full value spelling. -/
def fieldChars (field : String × List Char × RecordJson) : List Char :=
  ['"'] ++ field.1.toList ++ ['"', ':'] ++ field.2.1

/-- Comma-separated member spelling, in source order. -/
def fieldsChars : List (String × List Char × RecordJson) → List Char
  | [] => []
  | [field] => fieldChars field
  | field :: rest => fieldChars field ++ [','] ++ fieldsChars rest

/-- Complete field spellings assemble the JSON object grammar without dropping any member. -/
theorem fields_json {fields : List (String × List Char × RecordJson)}
    (h : FieldSpellings fields) (hk : ∀ f ∈ fields, PlainKey f.1) :
    JsonMembers (fieldsChars fields) (fields.map (fun f => (f.1, f.2.2))) := by
  induction h with
  | nil => exact .nil (by simp [JsonSpace, fieldsChars])
  | @cons key chars value tail hv ht ih =>
    have hkey := JsonText.plainString key (hk (key,chars,value) (by simp))
    have htail := ih (fun f hf => hk f (by simp [hf]))
    cases tail with
    | nil => simpa [fieldsChars, fieldChars, List.append_assoc] using JsonMembers.one hkey hv
    | cons f fs =>
      simpa [fieldsChars, fieldChars, List.append_assoc] using
        JsonMembers.cons hkey hv htail (by simp)

/-- Complete fields give a JSON object with exactly the supplied member sequence. -/
theorem object_json {fields : List (String × List Char × RecordJson)}
    (h : FieldSpellings fields) (hk : ∀ f ∈ fields, PlainKey f.1) :
    JsonText (['{'] ++ fieldsChars fields ++ ['}'])
      (.object (fields.map (fun f => (f.1, f.2.2)))) :=
  .atom (.object (fields_json h hk))

/-- The complete field sequence of an exported theorem. -/
def theoremFields (allChars paramChars : List Char) (alls params : List RecordJson)
    (nm type value : String) : List (String × List Char × RecordJson) :=
  [("all", ['['] ++ allChars ++ [']'], .array alls),
   ("levelParams", ['['] ++ paramChars ++ [']'], .array params),
   ("name", nm.toList, .number nm),
   ("type", type.toList, .number type),
   ("value", value.toList, .number value)]

/-- Every theorem field has its complete JSON spelling. -/
theorem theorem_fields_json {allChars paramChars alls params nm type value}
    (ha : JsonElements allChars alls) (hp : JsonElements paramChars params)
    (hn : JsonText nm.toList (.number nm)) (ht : JsonText type.toList (.number type))
    (hv : JsonText value.toList (.number value)) :
    JsonText (['{'] ++ fieldsChars (theoremFields allChars paramChars alls params nm type value) ++ ['}'])
      (.object ((theoremFields allChars paramChars alls params nm type value).map (fun f => (f.1,f.2.2)))) := by
  apply object_json
  · exact .cons (.atom (.array ha)) (.cons (.atom (.array hp)) (.cons hn (.cons ht (.cons hv .nil))))
  · intro f hf
    simp only [theoremFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num [PlainKey]

/-- The theorem field sequence resolves to its original source declaration. -/
theorem theorem_fields_resolve {tables : RecordTables} {allChars paramChars alls params nm type value}
    {allNames paramNames sourceName sourceType sourceValue}
    (ha : alls.mapM (fun j => j.nat >>= tables.names) = some allNames)
    (hp : params.mapM (fun j => j.nat >>= tables.names) = some paramNames)
    (hn : (RecordJson.number nm).nat >>= tables.names = some sourceName)
    (ht : (RecordJson.number type).nat >>= tables.exprs = some sourceType)
    (hv : (RecordJson.number value).nat >>= tables.exprs = some sourceValue) :
    readSourceEvent tables "thm"
      (.object ((theoremFields allChars paramChars alls params nm type value).map (fun f => (f.1,f.2.2)))) =
      some (.constant ⟨sourceName, .theoremK, paramNames, sourceType, some sourceValue, allNames, false⟩) := by
  change alls.mapM (fun j => j.nat.bind tables.names) = some allNames at ha
  change params.mapM (fun j => j.nat.bind tables.names) = some paramNames at hp
  change Option.bind _ _ = some sourceName at hn
  change Option.bind _ _ = some sourceType at ht
  change Option.bind _ _ = some sourceValue at hv
  simp [readSourceEvent, readSignature, theoremFields, RecordJson.exact, RecordJson.field,
    RecordJson.num, RecordTables.nameList, RecordTables.name, RecordTables.expr,
    RecordJson.elements, ha, hp, hn, ht, hv]

/-- The complete field sequence of a safe exported definition. -/
def definitionFields (allChars paramChars hintChars : List Char) (alls params : List RecordJson)
    (hint : RecordJson) (nm type value : String) : List (String × List Char × RecordJson) :=
  [("all", ['['] ++ allChars ++ [']'], .array alls),
   ("hints", hintChars, hint),
   ("levelParams", ['['] ++ paramChars ++ [']'], .array params),
   ("name", nm.toList, .number nm),
   ("safety", "\"safe\"".toList, .string "safe"),
   ("type", type.toList, .number type),
   ("value", value.toList, .number value)]

/-- Every safe definition field has its complete JSON spelling. -/
theorem definition_fields_json {allChars paramChars hintChars alls params hint nm type value}
    (ha : JsonElements allChars alls) (hp : JsonElements paramChars params)
    (hh : JsonText hintChars hint)
    (hn : JsonText nm.toList (.number nm)) (ht : JsonText type.toList (.number type))
    (hv : JsonText value.toList (.number value)) :
    JsonText (['{'] ++ fieldsChars (definitionFields allChars paramChars hintChars alls params hint nm type value) ++ ['}'])
      (.object ((definitionFields allChars paramChars hintChars alls params hint nm type value).map (fun f => (f.1,f.2.2)))) := by
  apply object_json
  · exact .cons (.atom (.array ha)) (.cons hh (.cons (.atom (.array hp))
      (.cons hn (.cons (JsonText.plainString "safe" (by decide)) (.cons ht (.cons hv .nil))))))
  · intro f hf
    simp only [definitionFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [PlainKey]

/-- Definition hint spellings retain the mathematical constructor and height. -/
inductive HintResolved : RecordJson → ConLeche.ReducibilityHint → Prop
  | abbrev : HintResolved (.string "abbrev") .abbrev
  | opaque : HintResolved (.string "opaque") .opaque
  | regular {text height} : (RecordJson.number text).nat = some height →
      HintResolved (.object [("regular", .number text)]) (.regular height)

/-- The safe definition field sequence resolves its hint and complete original signature. -/
theorem definition_fields_resolve {tables : RecordTables} {allChars paramChars hintChars alls params hint nm type value}
    {allNames paramNames sourceName sourceType sourceValue sourceHint}
    (ha : alls.mapM (fun j => j.nat >>= tables.names) = some allNames)
    (hp : params.mapM (fun j => j.nat >>= tables.names) = some paramNames)
    (hn : (RecordJson.number nm).nat >>= tables.names = some sourceName)
    (ht : (RecordJson.number type).nat >>= tables.exprs = some sourceType)
    (hv : (RecordJson.number value).nat >>= tables.exprs = some sourceValue)
    (hh : HintResolved hint sourceHint) :
    readSourceEvent tables "def"
      (.object ((definitionFields allChars paramChars hintChars alls params hint nm type value).map (fun f => (f.1,f.2.2)))) =
      some (.constant ⟨sourceName, .definition sourceHint "safe", paramNames, sourceType, some sourceValue, allNames, false⟩) := by
  change alls.mapM (fun j => j.nat.bind tables.names) = some allNames at ha
  change params.mapM (fun j => j.nat.bind tables.names) = some paramNames at hp
  change Option.bind _ _ = some sourceName at hn
  change Option.bind _ _ = some sourceType at ht
  change Option.bind _ _ = some sourceValue at hv
  cases hh <;>
    simp_all [readSourceEvent, readSignature, definitionFields, RecordJson.exact, RecordJson.field,
      RecordJson.num, RecordJson.str, RecordJson.text, RecordTables.nameList, RecordTables.name, RecordTables.expr,
      RecordJson.elements]

end
end Kernel.Proof.Reader
