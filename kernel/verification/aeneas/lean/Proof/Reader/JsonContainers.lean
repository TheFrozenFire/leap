import Proof.Reader.JsonAssembly

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Closing pending array children and installing the array item preserves every child reading and its order. -/
theorem json_array_assembly {text : Str} {before closed after : json.Document} {stackPrefix ids : List U32}
    {js : List RecordJson} {base : Usize} {first len index : U32}
    (hstack : before.stack.val = stackPrefix ++ ids) (hbase : base.val = stackPrefix.length)
    (hbound : before.links.val.length + before.stack.val.length ≤ U32.max)
    (hitems : before.items.val.length < U32.max)
    (hchildren : JsonChildren text before ids js)
    (hclose : json.Document.close before base = ok ((first,len),closed))
    (hpush : json.Document.push closed (.Array first len) = ok (index,after)) :
    JsonValueReads ⟨text,after,index⟩ (.array js) ∧ after.stack.val = stackPrefix ∧
      JsonArenaExtends before after := by
  have hb : base.val ≤ before.stack.val.length := by rw [hstack, List.length_append]; omega
  obtain ⟨hi, hl, hs, hf, hn, he⟩ := json_close_result hb hbound hclose
  have hb' : closed.items.val.length < U32.max := by simpa only [hi] using hitems
  obtain ⟨hpi, hpl, hps, hindex⟩ := json_push_result hb' hpush
  have he' := he.trans (json_push_extends hb' hpush)
  have hdrop : before.stack.val.drop base.val = ids := by rw [hstack,hbase,List.drop_left]
  have hlen : len.val = ids.length := by rw [hn,hstack,List.length_append,hbase]; omega
  have hlinks : after.links.val = before.links.val ++ ids := by rw [hpl,hl,hdrop]
  have hc := json_children_arena hchildren he'
  refine ⟨JsonValueReads.array (first := first) (len := len) ?_ ?_ ?_, ?_, he'⟩
  · apply item_eq
    simp [ItemAt,hpi,hindex]
  · exact hc.length_eq.symm.trans hlen.symm
  · have hr := json_array_link_block (v := ⟨text,after,index⟩) hc before.links.val []
      (by simpa using hlinks)
    simpa only [hf] using hr
  · rw [hps,hs,hstack,hbase,List.take_left]

/-- Closing alternating object children and installing the object item preserves every decoded key and value. -/
theorem json_object_assembly {text : Str} {before closed after : json.Document} {stackPrefix ids : List U32}
    {fs : List (String × RecordJson)} {base : Usize} {first len count index : U32}
    (hstack : before.stack.val = stackPrefix ++ ids) (hbase : base.val = stackPrefix.length)
    (hbound : before.links.val.length + before.stack.val.length ≤ U32.max)
    (hitems : before.items.val.length < U32.max)
    (hfields : JsonFields text before ids fs)
    (hclose : json.Document.close before base = ok ((first,len),closed))
    (hcount : count.val = len.val/2)
    (hpush : json.Document.push closed (.Object first count) = ok (index,after)) :
    JsonValueReads ⟨text,after,index⟩ (.object fs) ∧ after.stack.val = stackPrefix ∧
      JsonArenaExtends before after := by
  have hb : base.val ≤ before.stack.val.length := by rw [hstack, List.length_append]; omega
  obtain ⟨hi, hl, hs, hf, hn, he⟩ := json_close_result hb hbound hclose
  have hb' : closed.items.val.length < U32.max := by simpa only [hi] using hitems
  obtain ⟨hpi, hpl, hps, hindex⟩ := json_push_result hb' hpush
  have he' := he.trans (json_push_extends hb' hpush)
  have hdrop : before.stack.val.drop base.val = ids := by rw [hstack,hbase,List.drop_left]
  have hlen : len.val = ids.length := by rw [hn,hstack,List.length_append,hbase]; omega
  have hlinks : after.links.val = before.links.val ++ ids := by rw [hpl,hl,hdrop]
  have hc := json_fields_arena hfields he'
  refine ⟨JsonValueReads.object (first := first) (len := count) ?_ ?_ ?_, ?_, he'⟩
  · apply item_eq
    simp [ItemAt,hpi,hindex]
  · have hlength := json_fields_length hc
    omega
  · have hr := json_object_link_block (v := ⟨text,after,index⟩) hc before.links.val []
      (by simpa using hlinks)
    simpa only [hf] using hr
  · rw [hps,hs,hstack,hbase,List.take_left]

end

end Kernel.Proof.Reader
