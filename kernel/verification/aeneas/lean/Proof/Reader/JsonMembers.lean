import Proof.Reader.JsonAccessors
import Proof.Reader.NameDecoder

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A member chunk contains the key and value handles of one mathematical object field. -/
def MemberChunkReads (v : json.Value) (chunk : Slice U32) (field : String × RecordJson) : Prop :=
  ∃ key value, chunk.val = [key, value] ∧
    JsonValueReads {v with index := key} (.string field.1) ∧
    JsonValueReads {v with index := value} field.2

/-- Remaining member chunks enumerate exactly the remaining mathematical fields. -/
def MembersRead (members : core.iter.adapters.map.Map (core.slice.iter.ChunksExact U32)
    json.Value.members.closure) (fields : List (String × RecordJson)) : Prop :=
  List.Forall₂ (MemberChunkReads members.f) members.iter.chunks fields

private def PairLinksRead (v : json.Value) (links : List U32) (field : String × RecordJson) : Prop :=
  ∃ key value, links = [key, value] ∧
    JsonValueReads {v with index := key} (.string field.1) ∧
    JsonValueReads {v with index := value} field.2

/-- The object reading covers the exact alternating key/value link interval. -/
private theorem object_link_chunks (width : Nat) (positive : 0 < width) (two : width = 2) {v first fields}
    (reading : JsonObjectReads v first fields) :
    List.Forall₂ (PairLinksRead v)
      (List.toChunksExact width positive ((v.doc.links.val.drop first).take (2 * fields.length))).1 fields := by
  subst width
  induction fields generalizing first with
  | nil => cases reading; simp [List.toChunksExact, List.take_zero]
  | cons field fields ih =>
    cases reading with
    | @cons _ first key value k j _ hk hv hkey hvalue rest =>
      obtain ⟨bk, ek⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨bv, ev⟩ := List.getElem?_eq_some_iff.mp hv
      have head : v.doc.links.val.drop first = key :: value :: v.doc.links.val.drop (first + 2) := by
        rw [List.drop_eq_getElem_cons bk, ek, List.drop_eq_getElem_cons bv, ev]
      rw [head]
      have size : 2 * (fields.length + 1) = (2 * fields.length + 1) + 1 := by omega
      simp only [List.length_cons, size, List.take_succ_cons]
      rw [List.toChunksExact]
      split
      · rename_i impossible
        simp only [List.length_cons] at impossible
        omega
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
        exact .cons ⟨key, value, rfl, hkey, hvalue⟩ (ih rest)

private theorem forall₂_attach {α β : Type} {relation : α → β → Prop} {xs ys}
    (reading : List.Forall₂ relation xs ys) :
    List.Forall₂ (fun x y => relation x.val y) xs.attach ys := by
  induction reading with
  | nil => exact .nil
  | cons head tail ih =>
    rw [List.attach_cons]
    constructor
    · exact head
    · simpa only [List.forall₂_map_left_iff] using ih

/-- Successful member enumeration starts with exactly the complete mathematical field sequence. -/
theorem members_ok_reads {v fields members}
    (reading : JsonValueReads v (.object fields))
    (called : json.Value.members v = ok members) : MembersRead members fields := by
  cases reading with
  | object item count linksRead =>
    rename_i first len
    unfold json.Value.members at called
    simp only [item, bind_ok, lift] at called
    obtain ⟨width, multiplied, called⟩ := bind_eq_ok called
    obtain ⟨stop, added, called⟩ := bind_eq_ok called
    obtain ⟨links, sliced, called⟩ := bind_eq_ok called
    obtain ⟨chunks, chunked, called⟩ := bind_eq_ok called
    simp only [core.iter.traits.iterator.Iterator.map.default] at called
    cases Result.ok_injective called
    change UScalar.mul 2#usize (UScalar.cast .Usize len) = ok width at multiplied
    have widthEq := UScalar.mul_equiv 2#usize (UScalar.cast .Usize len)
    rw [multiplied] at widthEq
    simp only [Result.match.ok, U32.cast_Usize_val_eq] at widthEq
    have stopEq := UScalar.add_equiv (UScalar.cast .Usize first) width
    rw [added] at stopEq
    simp only [Result.match.ok, U32.cast_Usize_val_eq] at stopEq
    have sliceEq : links.val = v.doc.links.val.slice first.val stop.val := by
      simp only [alloc.vec.Vec.index] at sliced
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index at sliced
      split at sliced
      · cases Result.ok_injective sliced
        simp only [Slice.from_val, U32.cast_Usize_val_eq]
        rfl
      · simp at sliced
    unfold core.slice.Slice.chunks_exact at chunked
    split at chunked
    · rename_i positive
      cases Result.ok_injective chunked
      unfold MembersRead
      simp only [List.forall₂_map_left_iff]
      have interval : links.val = (v.doc.links.val.drop first.val).take (2 * fields.length) := by
        rw [sliceEq, List.slice]
        congr 1
        rw [count]
        scalar_tac
      have complete := object_link_chunks (2#usize).val positive (by rfl) linksRead
      rw [← interval] at complete
      simpa only [MemberChunkReads, PairLinksRead, Slice.from_val] using forall₂_attach complete
    · simp at chunked

/-- The member mapper decodes the complete key and retains the associated child value. -/
theorem member_chunk_reads {v chunk field pair next}
    (reading : MemberChunkReads v chunk field)
    (called : json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue.call_mut
      v chunk = ok (pair, next)) :
    next = v ∧ (∃ cow, pair.1 = .Ok cow ∧ CowStringReads cow field.1) ∧
      JsonValueReads pair.2 field.2 := by
  obtain ⟨key, value, shape, keyRead, valueRead⟩ := reading
  cases keyRead with
  | string keyCall textRead =>
    simp only [json.Value.as_str] at keyCall
    obtain ⟨item, itemCall, keyCall⟩ := bind_eq_ok keyCall
    have itemStored := itemAt_iff.mpr itemCall
    simp only [ItemAt] at itemStored
    simp [json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue.call_mut,
      Slice.index_usize, Slice.getElem?_Usize_eq, shape, bind_ok, lift] at called
    simp only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, U32.cast_Usize_val_eq, itemStored, bind_ok,
      json.Value.at] at called
    simp only [keyCall, bind_ok] at called
    cases Result.ok_injective called
    exact ⟨rfl, ⟨_, rfl, textRead⟩, valueRead⟩

/-- The result of one member step agrees with the first remaining mathematical field. -/
def MemberStepReads
    (item : Option ((core.result.Result (alloc.borrow.Cow Str String) error_ast.Error) × json.Value))
    (fields : List (String × RecordJson)) : Prop :=
  match item, fields with
  | none, [] => True
  | some pair, field :: _ =>
      (∃ cow, pair.1 = .Ok cow ∧ CowStringReads cow field.1) ∧ JsonValueReads pair.2 field.2
  | _, _ => False

/-- Each successful member step yields the first remaining field and preserves its complete tail. -/
theorem members_next_reads {members next item fields}
    (reading : MembersRead members fields)
    (called : StdModel.mapNext (core.iter.traits.iterator.IteratorChunksExact U32)
      json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue
      members = ok (item, next)) :
    MembersRead next fields.tail ∧ MemberStepReads item fields := by
  simp only [json.Value.members.closure] at *
  rcases members with ⟨⟨chunks, remainder⟩, v⟩
  change List.Forall₂ (MemberChunkReads v) chunks fields at reading
  unfold StdModel.mapNext at called
  cases reading with
  | nil =>
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok] at called
    cases Result.ok_injective called
    exact ⟨.nil, trivial⟩
  | @cons chunk field chunks fields head tail =>
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok] at called
    dsimp! only at called
    change (do
      let (pair, closure) ←
        json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue.call_mut
          v chunk
      ok (some pair, {iter := {chunks := chunks, remainder := remainder}, f := closure})) =
        ok (item, next) at called
    obtain ⟨⟨pair, closure⟩, mapped, called⟩ := bind_eq_ok called
    dsimp! only at called
    obtain ⟨same, key, value⟩ := member_chunk_reads head mapped
    have final : (some pair, {iter := {chunks := chunks, remainder := remainder}, f := closure}) =
        (item, next) := Result.ok_injective (by simpa only using called)
    cases final
    exact ⟨by simpa only [MembersRead, same, List.tail_cons] using tail, key, value⟩

/-- Valid UTF-8 string slices reading the same string have identical bytes. -/
theorem strReads_injective {a b : Str} {text : String}
    (ha : StrReads a text) (hb : StrReads b text) : a = b := by
  apply (Slice.eq_iff a b).mpr
  have bytes := (strReads_iff_bytes.mp ha).trans (strReads_iff_bytes.mp hb).symm
  have lists := congrArg (fun bytes : ByteArray => bytes.data.toList) bytes
  simp only [strBytes, List.toList_toArray] at lists
  apply (List.map_inj_right ?_).mp lists
  intro x y equal
  apply UScalar.eq_of_val_eq
  have equal := congrArg UInt8.toNat equal
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  simpa only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using equal

/-- Comparing decoded JSON strings tests their mathematical string equality. -/
theorem cow_eq_reads {cow : alloc.borrow.Cow Str String} {key : Str} {text needle : String} {answer}
    (reading : CowStringReads cow text) (keyRead : StrReads key needle)
    (called : alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq cow key = ok answer) :
    answer = (text == needle) := by
  unfold alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq at called
  obtain ⟨encoded, encodedCall, called⟩ := bind_eq_ok called
  have actual : StrReads encoded text := by
    cases cow with
    | Borrowed bytes =>
      cases Result.ok_injective encodedCall
      exact reading
    | Owned value =>
      cases reading
      exact str_of_string_reads encodedCall
  cases Result.ok_injective called
  by_cases equal : text = needle
  · subst needle
    rw [strReads_injective actual keyRead]
    simp
  · have different : encoded ≠ key := by
      rintro rfl
      exact equal (actual.functional keyRead)
    simp [different, equal]

/-- The generated member predicate compares the decoded first component and retains its lookup key. -/
theorem member_predicate_reads {key text cow needle value answer next}
    (keyRead : StrReads key text) (reading : CowStringReads cow needle)
    (called : json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorValueBool.call_mut
      key (.Ok cow, value) = ok (answer, next)) :
    answer = (needle == text) ∧ next = key := by
  simp only [json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorValueBool.call_mut,
    core.result.Result.as_ref, core.result.Result.is_ok_and,
    json.Value.get.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Cow2StrStringBool.call_once,
    bind_ok] at called
  obtain ⟨equal, compared, called⟩ := bind_eq_ok called
  have correct := cow_eq_reads reading keyRead compared
  cases Result.ok_injective called
  exact ⟨correct, rfl⟩

/-- A member search returns the first matching complete field, or no field when none matches. -/
def MemberFoundReads
    (found : Option ((core.result.Result (alloc.borrow.Cow Str String) error_ast.Error) × json.Value))
    (expected : Option (String × RecordJson)) : Prop :=
  match found, expected with
  | none, none => True
  | some pair, some field =>
      (∃ cow, pair.1 = .Ok cow ∧ CowStringReads cow field.1) ∧ JsonValueReads pair.2 field.2
  | _, _ => False

/-- Generated object search implements the ordered mathematical field search. -/
theorem members_find_reads (text : String) : ∀ members key result fields,
    StdModel.find
      (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact U32)
        json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue)
      json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorValueBool
      members key = ok result →
    StrReads key text → MembersRead members fields →
    MemberFoundReads result.1 (fields.find? (fun field => field.1 == text)) := by
  partial_induct StdModel.find
  intro loop ih members key result fields called keyRead reading
  dsimp! only at called
  obtain ⟨⟨item, next⟩, advanced, called⟩ := bind_eq_ok called
  obtain ⟨tailRead, headRead⟩ := members_next_reads reading advanced
  cases fields with
  | nil =>
    cases item with
    | some pair => exact headRead.elim
    | none =>
      cases Result.ok_injective called
      trivial
  | cons field fields =>
    cases item with
    | none => exact headRead.elim
    | some pair =>
      obtain ⟨⟨cow, keyEq, cowRead⟩, childRead⟩ := headRead
      obtain ⟨⟨answer, nextKey⟩, tested, called⟩ := bind_eq_ok called
      dsimp! only at called
      have compared := member_predicate_reads keyRead cowRead (by simpa only [← keyEq, Prod.mk.eta] using tested)
      obtain ⟨answerEq, sameKey⟩ := compared
      subst nextKey
      split at called
      · rename_i yes
        cases Result.ok_injective called
        have yes : (field.1 == text) = true := answerEq ▸ yes
        simp only [List.find?_cons, yes, MemberFoundReads]
        exact ⟨⟨cow, keyEq, cowRead⟩, childRead⟩
      · rename_i no
        have no : (field.1 == text) = false := by
          cases answer <;> simp_all
        simp only [List.find?_cons, no]
        exact ih _ _ _ _ called keyRead tailRead

/-- A generated optional field access agrees exactly with the mathematical object's first matching field. -/
def FieldResultReads (found : Option json.Value) (expected : Option RecordJson) : Prop :=
  match found, expected with
  | none, none => True
  | some value, some source => JsonValueReads value source
  | _, _ => False

/-- Successful lookup preserves both field presence and the complete mathematical child value. -/
theorem get_object_reads {v fields key text found}
    (reading : JsonValueReads v (.object fields)) (keyRead : StrReads key text)
    (called : json.Value.get v key = ok found) :
    FieldResultReads found ((RecordJson.object fields).field text) := by
  unfold json.Value.get at called
  obtain ⟨members, memberCall, called⟩ := bind_eq_ok called
  have membersRead := members_ok_reads reading memberCall
  obtain ⟨⟨item, next⟩, searched, called⟩ := bind_eq_ok called
  dsimp! only at called
  have result := members_find_reads text _ _ _ _ searched keyRead membersRead
  cases foundField : fields.find? (fun field => field.1 == text) with
  | none =>
    rw [foundField] at result
    cases item with
    | some pair => exact result.elim
    | none =>
      simp only [core.option.Option.map] at called
      cases Result.ok_injective called
      simp only [RecordJson.field, foundField, Option.map_none, FieldResultReads]
  | some field =>
    rw [foundField] at result
    cases item with
    | none => exact result.elim
    | some pair =>
      simp only [core.option.Option.map,
        json.Value.get.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairResultCow1StrStringErrorValueValue.call_once] at called
      dsimp! only at called
      have final : some pair.2 = found := Result.ok_injective (by simpa only [bind_ok, bind_tc_ok] using called)
      cases final
      simpa only [RecordJson.field, foundField, Option.map_some, FieldResultReads] using result.2

/-- Required-field access reads the same complete child as the mathematical object. -/
theorem field_object_reads {v fields key text found}
    (reading : JsonValueReads v (.object fields)) (keyRead : StrReads key text)
    (called : json.Value.field v key = ok (.Ok found)) :
    ∃ source, (RecordJson.object fields).field text = some source ∧ JsonValueReads found source := by
  have result := get_object_reads reading keyRead (field_iff_get.mp called)
  cases source : (RecordJson.object fields).field text with
  | none => rw [source] at result; exact result.elim
  | some value => exact ⟨value, rfl, by simpa only [FieldResultReads, source] using result⟩

end
end Kernel.Proof.Reader
