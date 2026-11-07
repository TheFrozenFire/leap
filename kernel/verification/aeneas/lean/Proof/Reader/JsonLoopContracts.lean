import Proof.Reader.JsonLeaves

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A container parser starts at its known opening delimiter. -/
def JsonContainerContract (text : Str) (bytes : Slice U8) (token : U8)
    (f : json.Document → Usize → Usize →
      Result ((core.result.Result U32 error_ast.Error) × json.Document × Usize)) : Prop :=
  ∀ before start depth id after stop,
    f before start depth = ok (.Ok id,after,stop) →
    JsonBudget before start.val → bytes.val[start.val]? = some token →
    JsonValueResult text bytes before start.val after stop.val id

/-- A completed array loop installs a nonempty suffix of children and consumes the closing delimiter. -/
def JsonArrayLoopResult (text : Str) (bytes : Slice U8) (before : json.Document) (start : Nat)
    (after : json.Document) (stop : Nat) : Prop :=
  start < stop ∧ stop ≤ bytes.val.length ∧ after.items.val.length < stop ∧
    JsonBudget after stop ∧ JsonArenaExtends before after ∧
    after.links.val.length + after.stack.val.length + before.items.val.length ≤
      after.items.val.length + before.links.val.length + before.stack.val.length ∧
    ∃ ids js cs, after.stack.val = before.stack.val ++ ids ∧ JsonChildren text after ids js ∧
      js ≠ [] ∧ bytes.val.slice start stop = jsonUtf8 (cs ++ [']']) ∧ JsonElements cs js

/-- A completed object loop installs a nonempty suffix of fields and consumes the closing delimiter. -/
def JsonObjectLoopResult (text : Str) (bytes : Slice U8) (before : json.Document) (start : Nat)
    (after : json.Document) (stop : Nat) : Prop :=
  start < stop ∧ stop ≤ bytes.val.length ∧ after.items.val.length < stop ∧
    JsonBudget after stop ∧ JsonArenaExtends before after ∧
    after.links.val.length + after.stack.val.length + before.items.val.length ≤
      after.items.val.length + before.links.val.length + before.stack.val.length ∧
    ∃ ids fs cs, after.stack.val = before.stack.val ++ ids ∧ JsonFields text after ids fs ∧
      fs ≠ [] ∧ bytes.val.slice start stop = jsonUtf8 (cs ++ ['}']) ∧ JsonMembers cs fs

/-- Container loops either reject their input or finish with the appropriate ordered children. -/
def JsonLoopContract (P : json.Document → Nat → json.Document → Nat → Prop)
    (bytes : Slice U8)
    (f : json.Document → Usize → Usize → Usize → Option U8 → Usize →
      Result ((core.result.Result U32 error_ast.Error × json.Document × Usize) ⊕ (json.Document × Usize))) : Prop :=
  ∀ before start depth base token limit result,
    f before start depth base token limit = ok result →
    JsonBudget before start.val → start.val ≤ bytes.val.length →
    match result with
    | .inl (.Ok _,_,_) => False
    | .inl (.Err _,_,_) => True
    | .inr (after,stop) => P before start.val after stop.val

/-- A value followed by whitespace and an ASCII delimiter has the expected complete byte span. -/
theorem json_value_delimiter {text : Str} {bytes : Slice U8} {before after : json.Document}
    {start mid pos stop : Usize} {id : U32} {c : Char} {b : U8}
    (hv : JsonValueResult text bytes before start.val after mid.val id)
    (hw : json.skip_whitespace bytes mid = ok pos) (hn : 10#u8 ∉ bytes.val)
    (ht : bytes.val[pos.val]? = some b) (he : stop.val = pos.val+1)
    (hc : jsonUtf8 [c] = [b]) :
    ∃ j cs, JsonValueReads ⟨text,after,id⟩ j ∧ JsonText cs j ∧
      bytes.val.slice start.val stop.val = jsonUtf8 (cs ++ [c]) ∧
      mid.val ≤ pos.val ∧ stop.val ≤ bytes.val.length := by
  obtain ⟨hp,hr,_,_,_,_,j,hj,cs,hs,hg⟩ := hv
  obtain ⟨hl,hbound,ws,hws,hwg⟩ := json_whitespace_span hw hr hn
  have hb := (List.getElem?_eq_some_iff.mp ht).1
  refine ⟨j,cs++ws,hj,json_text_append hg hwg,?_,hl,by omega⟩
  rw [json_interval_join bytes (by omega : start.val ≤ mid.val) (by omega),hs,
    json_interval_join bytes hl (by omega),hws,he,json_byte_interval ht]
  simp only [jsonUtf8_append,List.append_assoc,hc]

end
end Kernel.Proof.Reader
