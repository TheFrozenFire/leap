import Proof.Reader.NameStrings
import Proof.Reader.NameFrames

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- A successful iterator search returns only yielded elements and preserves its iterator invariant. -/
theorem find_invariant {I P T : Type} (it : core.iter.traits.iterator.Iterator I T)
    (predicate : core.ops.function.FnMut P T Bool) (Inv : I → Prop) (Good : T → Prop)
    (hn : ∀ before after item, Inv before → it.next before = ok (item,after) →
      Inv after ∧ ∀ x, item = some x → Good x) :
    ∀ before p result, StdModel.find it predicate before p = ok result → Inv before →
      Inv result.2 ∧ ∀ x, result.1 = some x → Good x := by
  partial_induct StdModel.find
  intro loop ih before p result h hw
  dsimp! only at h
  obtain ⟨⟨item,state⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨hw',hg⟩ := hn _ _ _ hw hs
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨hw',by simp⟩
  | some x =>
    obtain ⟨⟨keep,p'⟩, _, h⟩ := bind_eq_ok h
    dsimp! only at h
    split at h
    · cases Result.ok_injective h
      exact ⟨hw',fun _ hx => Option.some.inj hx ▸ hg _ rfl⟩
    · exact ih _ _ _ h hw'

/-- JSON member enumeration retains the original value as its mapping closure. -/
theorem members_value {v : json.Value} {members}
    (h : json.Value.members v = ok members) : members.f = v := by
  unfold json.Value.members at h
  repeat' dependency_step h
  all_goals
    simp only [core.iter.traits.iterator.Iterator.map.default] at h
    cases Result.ok_injective h
    rfl

/-- A member iterator keeps the same source text in its closure and every yielded child. -/
theorem member_next_text {members next item} {text : Str}
    (hw : members.f.text = text)
    (h : StdModel.mapNext (core.iter.traits.iterator.IteratorChunksExact U32)
      json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue
      members = ok (item,next)) :
    next.f.text = text ∧ ∀ pair, item = some pair → pair.2.text = text := by
  unfold StdModel.mapNext at h
  obtain ⟨⟨item',iter⟩, _, h⟩ := bind_eq_ok h
  cases item' with
  | none => cases Result.ok_injective h; exact ⟨hw,by simp⟩
  | some chunk =>
    obtain ⟨⟨pair,closure⟩, hc, h⟩ := bind_eq_ok h
    simp only [json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue,
      json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue.call_mut] at hc
    repeat' (first | simp only [json.Value.at, bind_ok] at hc | dependency_step hc)
    all_goals
      cases Result.ok_injective hc
      cases Result.ok_injective h
      exact ⟨hw,fun _ he => Option.some.inj he ▸ hw⟩

/-- Successful object lookups retain the original UTF-8 source text. -/
theorem get_text {v out : json.Value} {key : Str}
    (h : json.Value.get v key = ok (some out)) : out.text = v.text := by
  unfold json.Value.get at h
  obtain ⟨members, hm, h⟩ := bind_eq_ok h
  have hv := members_value hm
  obtain ⟨⟨found,next⟩, hf, h⟩ := bind_eq_ok h
  have hs := find_invariant
    (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact U32)
      json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorValue)
    json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorValueBool
    (fun state => state.f.text = v.text) (fun pair => pair.2.text = v.text)
    (fun _ _ _ hw hn => member_next_text hw hn) _ _ _ hf (congrArg json.Value.text hv)
  cases found with
  | none => simp [core.option.Option.map] at h
  | some pair =>
    dsimp! only at h
    simp only [core.option.Option.map,
      json.Value.get.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairResultCow1StrStringErrorValueValue.call_once] at h
    dsimp! only at h
    obtain ⟨mapped,hm,h⟩ := bind_eq_ok h
    have he : pair.2 = mapped := Result.ok_injective hm
    have he' : mapped = out := Option.some.inj (Result.ok_injective h)
    exact he.trans he' ▸ hs.2 _ rfl

/-- Successful required-field access retains the source string. -/
theorem field_text {v out : json.Value} {key : Str}
    (h : json.Value.field v key = ok (.Ok out)) : out.text = v.text :=
  get_text (field_iff_get.mp h)

/-- Exact object-shape validation returns the original JSON value. -/
theorem exactly_value {v out : json.Value} {keys}
    (h : ingest.exactly v keys = ok (.Ok out)) : out = v := by
  unfold ingest.exactly at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h <;> rfl

/-- Escape decoding returns either an error or an owned string. -/
theorem decode_loop_no_success (raw : Str) (bytes : Slice U8) : ∀ out run cursor cow,
    json.decode_loop raw bytes out run cursor = ok (.inl (.Ok cow)) → False := by
  partial_induct json.decode_loop
  intro loop ih out run cursor cow h
  dsimp! only at h
  repeat' dependency_step h
  all_goals first
  | cases Result.ok_injective h
  | exact ih _ _ _ _ h

/-- Successful string access produces a readable borrowed string or a Lean-owned string. -/
theorem as_str_readable {v : json.Value} {cow}
    (hw : StrReadable v.text) (h : json.Value.as_str v = ok (.Ok cow)) :
    ∃ text, CowStringReads cow text := by
  unfold json.Value.as_str at h
  obtain ⟨item, _, h⟩ := bind_eq_ok h
  unfold json.decode at h
  repeat' (first
    | (guard_cursor_call h Str.Insts.CoreOpsIndexIndex.index
       have step := bind_eq_ok h
       clear h
       obtain ⟨raw, hi, h⟩ := step
       have hr := str_index_readable hw hi)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; exact hr)
  | (cases Result.ok_injective h; exact ⟨_,rfl⟩)
  | (cases Result.ok_injective h <;>
     exact (decode_loop_no_success _ _ _ _ _ _ (by assumption)).elim)

/-- Owning a decoded string retains a UTF-8 structural name component. -/
theorem box_cow_readable {cow : alloc.borrow.Cow Str String} {bytes}
    (hw : ∃ text, CowStringReads cow text)
    (h : core.convert.IntoFrom.into BoxStr.Insts.CoreConvertFromCow0StrString cow = ok bytes) :
    StrReadable bytes := by
  obtain ⟨text,hr⟩ := hw
  cases cow with
  | Borrowed raw =>
    cases Result.ok_injective h
    exact ⟨text,hr⟩
  | Owned value =>
    exact ⟨value,str_of_string_reads h⟩

/-- A successfully parsed JSON value uses the supplied source text. -/
theorem parsed_value_text {doc after : json.Document} {line : Str} {root : json.Value}
    (h : json.Document.parse doc line = ok (.Ok root,after)) : root.text = line := by
  unfold json.Document.parse at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h <;> rfl

/-- Name-record decoding supplies valid UTF-8 components directly from the reader's input string. -/
theorem decode_name_readable {doc after : json.Document} {line : Str} {ix arg part}
    (hw : StrReadable line)
    (h : ingest.decode doc line = ok (.Ok (.Name ix arg part),after)) : NamePartReadable part := by
  unfold ingest.decode at h
  obtain ⟨⟨status,parsed⟩, hp, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp at h
  | Ok root =>
    have hroot : StrReadable root.text := by rw [parsed_value_text hp]; exact hw
    repeat' dependency_step h
    all_goals cases Result.ok_injective h
    all_goals dsimp only [NamePartReadable]
    all_goals first
      | trivial
      | (apply box_cow_readable (h := by assumption)
         apply as_str_readable (h := by assumption)
         have ht := field_text (by assumption)
         rw [ht]
         have he := exactly_value (by assumption)
         rw [he]
         have hg := get_text (by assumption)
         rw [hg]
         exact hroot)

end
end Kernel.Proof.Reader
