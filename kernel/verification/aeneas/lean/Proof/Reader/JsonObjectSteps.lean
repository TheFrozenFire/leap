import Proof.Reader.JsonArraySteps

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A successfully installed string item has a string reading in its value span. -/
theorem json_string_result_shape {text : Str} {bytes : Slice U8} {before after : json.Document}
    {start stop : Nat} {id a z : U32} {escaped : Bool}
    (hv : JsonValueResult text bytes before start after stop id)
    (hi : json.Value.item ⟨text,after,id⟩ = ok (.String a z escaped)) :
    ∃ k, JsonValueReads ⟨text,after,id⟩ (.string k) ∧ JsonSpan bytes start stop (.string k) := by
  obtain ⟨_,_,_,_,_,_,j,hj,hs⟩ := hv
  cases hj with
  | string hread hc => exact ⟨_,.string hread hc,hs⟩
  | null hn => simp [hi] at hn
  | bool hb => have hn := as_bool_item hb; simp [hi] at hn
  | number hn _ _ => simp [hi] at hn
  | array hn _ _ => simp [hi] at hn
  | object hn _ _ => simp [hi] at hn

/-- A parsed field holds two pending roots and the exact key-colon-value source. -/
def JsonFieldResult (text : Str) (bytes : Slice U8) (before : json.Document) (start : Nat)
    (after : json.Document) (stop : Nat) : Prop :=
  start < stop ∧ stop ≤ bytes.val.length ∧ JsonBudget after stop ∧ JsonArenaExtends before after ∧
    after.links.val.length + after.stack.val.length + before.items.val.length ≤
      after.items.val.length + before.links.val.length + before.stack.val.length ∧
    ∃ key value k j kc vc, after.stack.val = before.stack.val ++ [key,value] ∧
      JsonValueReads ⟨text,after,key⟩ (.string k) ∧ JsonValueReads ⟨text,after,value⟩ j ∧
      JsonText kc (.string k) ∧ JsonText vc j ∧
      bytes.val.slice start stop = jsonUtf8 (kc ++ [':'] ++ vc)

/-- String-key parsing, the colon check, and value parsing assemble one complete pending field. -/
theorem json_field_result {text : Str} {bytes : Slice U8} {before keys parsed : json.Document}
    {start keyend colon next stop : Usize} {key value : U32} {k : String}
    {stack1 stack2 : alloc.vec.Vec U32}
    (hb : JsonBudget before start.val)
    (hk : JsonValueResult text bytes before start.val keys keyend.val key)
    (hkey : JsonValueReads ⟨text,keys,key⟩ (.string k))
    (hw : json.skip_whitespace bytes keyend = ok colon) (hn : 10#u8 ∉ bytes.val)
    (hc : bytes.val[colon.val]? = some 58#u8) (he : next.val = colon.val+1)
    (hv : JsonValueResult text bytes keys next.val parsed stop.val value)
    (hp1 : alloc.vec.Vec.push parsed.stack key = ok stack1)
    (hp2 : alloc.vec.Vec.push stack1 value = ok stack2) :
    JsonFieldResult text bytes before start.val {parsed with stack := stack2} stop.val := by
  obtain ⟨kj,kc,hkj,hkg,hks,hle,hr⟩ := json_value_delimiter hk hw hn hc he (c := ':') rfl
  have hke := jsonValueReads_functional hkj hkey
  subst kj
  obtain ⟨hl,hr',hbudget,hstack,ha,hbalance,j,hj,vc,hvs,hvg⟩ := hv
  have hkeybalance := hk.2.2.2.2.2.1
  have hkeyprogress := hk.1
  have hkeystack := hk.2.2.2.1
  have hkext := hk.2.2.2.2.1
  have hs1 := json_vec_push hp1
  have hs2 := json_vec_push hp2
  have hstack2 : stack2.val = before.stack.val ++ [key,value] := by
    rw [hs2,hs1,hstack,hkeystack]
    simp only [List.append_assoc,List.singleton_append]
  have hbudget1 := hbudget.1
  have hbefore := hb.2
  have hbalance2 : parsed.links.val.length + stack2.val.length + before.items.val.length ≤
      parsed.items.val.length + before.links.val.length + before.stack.val.length := by
    simp only [hs2,hs1,List.length_append,List.length_singleton]
    omega
  have hparsed := json_stack_arena parsed stack2
  refine ⟨by omega,hr',?_,hkext.trans (ha.trans hparsed),hbalance2,
    key,value,k,j,kc,vc,hstack2,jsonValueReads_arena hkey (ha.trans hparsed),
    jsonValueReads_arena hj hparsed,hkg,hvg,?_⟩
  · exact ⟨hbudget1,by dsimp; omega⟩
  · rw [json_interval_join bytes (by omega : start.val ≤ next.val) (by omega),hks,hvs]
    simp only [jsonUtf8_append,List.append_assoc]

/-- The last field and closing brace complete a nonempty ordered object suffix. -/
theorem json_object_loop_one {text : Str} {bytes : Slice U8} {before parsed : json.Document}
    {start mid pos stop : Usize}
    (hf : JsonFieldResult text bytes before start.val parsed mid.val)
    (hw : json.skip_whitespace bytes mid = ok pos) (hn : 10#u8 ∉ bytes.val)
    (ht : bytes.val[pos.val]? = some 125#u8) (he : stop.val = pos.val+1) :
    JsonObjectLoopResult text bytes before start.val parsed stop.val := by
  obtain ⟨hl,hr,hb,ha,hbalance,key,value,k,j,kc,vc,hs,hk,hv,hkg,hvg,hspan⟩ := hf
  obtain ⟨hle,hbound,ws,hws,hwg⟩ := json_whitespace_span hw hr hn
  have hpos := (List.getElem?_eq_some_iff.mp ht).1
  have hi := hb.1
  refine ⟨by omega,by omega,by omega,⟨by omega,hb.2⟩,ha,hbalance,
    [key,value],[(k,j)],kc++[':']++(vc++ws),hs,.cons hk hv .nil,by simp,?_,
    .one hkg (json_text_append hvg hwg)⟩
  rw [json_interval_join bytes (by omega : start.val ≤ mid.val) (by omega),hspan,
    json_interval_join bytes hle (by omega),hws,he,json_byte_interval ht]
  simp only [jsonUtf8_append,List.append_assoc]
  rfl

/-- A field followed by a comma composes with the recursively parsed remaining fields. -/
theorem json_object_loop_more {text : Str} {bytes : Slice U8} {before parsed after : json.Document}
    {start mid pos next stop : Usize}
    (hf : JsonFieldResult text bytes before start.val parsed mid.val)
    (hw : json.skip_whitespace bytes mid = ok pos) (hn : 10#u8 ∉ bytes.val)
    (ht : bytes.val[pos.val]? = some 44#u8) (he : next.val = pos.val+1)
    (htail : JsonObjectLoopResult text bytes parsed next.val after stop.val) :
    JsonObjectLoopResult text bytes before start.val after stop.val := by
  obtain ⟨hl,hr,hb,ha,hbalance,key,value,k,j,kc,vc,hs,hk,hv,hkg,hvg,hspan⟩ := hf
  obtain ⟨hle,hbound,ws,hws,hwg⟩ := json_whitespace_span hw hr hn
  obtain ⟨hp,hr',hi,hb',ha',hbalance',ids,fs,rest,hstack,hfields,hne,htail,hg⟩ := htail
  refine ⟨by omega,hr',hi,hb',ha.trans ha',by omega,
    key::value::ids,(k,j)::fs,kc++[':']++(vc++ws)++[',']++rest,?_,?_,by simp,?_,
    .cons hkg (json_text_append hvg hwg) hg hne⟩
  · rw [hstack,hs,List.append_assoc]
    rfl
  · exact .cons (jsonValueReads_arena hk ha') (jsonValueReads_arena hv ha') hfields
  · rw [json_interval_join bytes (by omega : start.val ≤ next.val) (by omega),
      json_interval_join bytes (by omega : start.val ≤ mid.val) (by omega),hspan,
      json_interval_join bytes hle (by omega),hws,htail,he,json_byte_interval ht]
    simp only [jsonUtf8_append,List.append_assoc]
    rfl

end
end Kernel.Proof.Reader
