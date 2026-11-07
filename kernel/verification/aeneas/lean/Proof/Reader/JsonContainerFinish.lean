import Proof.Reader.JsonObjectSteps

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Closing a pending suffix and installing its root preserves arena space and the caller's stack. -/
theorem json_container_result {text : Str} {bytes : Slice U8} {before pending closed after : json.Document}
    {start stop : Nat} {base : Usize} {first len id : U32} {item : json.Item} {j : RecordJson}
    (hsize : bytes.val.length < U32.max) (hl : start < stop) (hr : stop ≤ bytes.val.length)
    (hi : pending.items.val.length < stop) (hb : JsonBudget pending stop)
    (ha : JsonArenaExtends before pending)
    (hbalance : pending.links.val.length + pending.stack.val.length + before.items.val.length ≤
      pending.items.val.length + before.links.val.length + before.stack.val.length)
    (hbase : base.val = before.stack.val.length) (hstack : base.val ≤ pending.stack.val.length)
    (hclose : json.Document.close pending base = ok ((first,len),closed))
    (hpush : json.Document.push closed item = ok (id,after))
    (hread : JsonValueReads ⟨text,after,id⟩ j) (hs : after.stack.val = before.stack.val)
    (hspan : JsonSpan bytes start stop j) :
    JsonValueResult text bytes before start after stop id := by
  have hbound : pending.links.val.length + pending.stack.val.length ≤ U32.max := by
    have := hb.2
    omega
  obtain ⟨hci,hcl,hcs,_,_,hca⟩ := json_close_result hstack hbound hclose
  have hib : closed.items.val.length < U32.max := by rw [hci]; omega
  obtain ⟨hpi,hpl,hps,_⟩ := json_push_result hib hpush
  have hext := ha.trans (hca.trans (json_push_extends hib hpush))
  have hsum : after.links.val.length + after.stack.val.length =
      pending.links.val.length + pending.stack.val.length := by
    rw [hpl,hps,hcl,hcs,List.length_append,List.length_drop,List.length_take]
    omega
  have his : after.items.val.length = pending.items.val.length+1 := by
    rw [hpi,hci,List.length_append,List.length_singleton]
  refine ⟨hl,hr,⟨by omega,by have := hb.2; omega⟩,?_,hext,by omega,j,hread,hspan⟩
  exact alloc.vec.Vec.ext _ _ hs

/-- Array closing connects a pending child suffix to its complete grammatical value. -/
theorem json_array_result {text : Str} {bytes : Slice U8} {before pending closed after : json.Document}
    {start stop : Nat} {base : Usize} {first len id : U32} {ids : List U32} {js : List RecordJson}
    (hsize : bytes.val.length < U32.max) (hl : start < stop) (hr : stop ≤ bytes.val.length)
    (hi : pending.items.val.length < stop) (hb : JsonBudget pending stop)
    (ha : JsonArenaExtends before pending)
    (hbalance : pending.links.val.length + pending.stack.val.length + before.items.val.length ≤
      pending.items.val.length + before.links.val.length + before.stack.val.length)
    (hbase : base.val = before.stack.val.length)
    (hstack : pending.stack.val = before.stack.val ++ ids) (hchildren : JsonChildren text pending ids js)
    (hclose : json.Document.close pending base = ok ((first,len),closed))
    (hpush : json.Document.push closed (.Array first len) = ok (id,after))
    (hspan : JsonSpan bytes start stop (.array js)) :
    JsonValueResult text bytes before start after stop id := by
  have hbound : pending.links.val.length + pending.stack.val.length ≤ U32.max := by
    have := hb.2; omega
  obtain ⟨hj,hs,_⟩ := json_array_assembly hstack hbase hbound (by omega) hchildren hclose hpush
  exact json_container_result hsize hl hr hi hb ha hbalance hbase
    (by rw [hstack,hbase,List.length_append]; omega) hclose hpush hj hs hspan

/-- Object closing connects alternating pending keys and values to their complete grammatical object. -/
theorem json_object_result {text : Str} {bytes : Slice U8} {before pending closed after : json.Document}
    {start stop : Nat} {base : Usize} {first len count id : U32} {ids : List U32} {fs : List (String × RecordJson)}
    (hsize : bytes.val.length < U32.max) (hl : start < stop) (hr : stop ≤ bytes.val.length)
    (hi : pending.items.val.length < stop) (hb : JsonBudget pending stop)
    (ha : JsonArenaExtends before pending)
    (hbalance : pending.links.val.length + pending.stack.val.length + before.items.val.length ≤
      pending.items.val.length + before.links.val.length + before.stack.val.length)
    (hbase : base.val = before.stack.val.length)
    (hstack : pending.stack.val = before.stack.val ++ ids) (hfields : JsonFields text pending ids fs)
    (hclose : json.Document.close pending base = ok ((first,len),closed))
    (hcount : count.val = len.val/2)
    (hpush : json.Document.push closed (.Object first count) = ok (id,after))
    (hspan : JsonSpan bytes start stop (.object fs)) :
    JsonValueResult text bytes before start after stop id := by
  have hbound : pending.links.val.length + pending.stack.val.length ≤ U32.max := by
    have := hb.2; omega
  obtain ⟨hj,hs,_⟩ := json_object_assembly hstack hbase hbound (by omega) hfields hclose hcount hpush
  exact json_container_result hsize hl hr hi hb ha hbalance hbase
    (by rw [hstack,hbase,List.length_append]; omega) hclose hpush hj hs hspan

end
end Kernel.Proof.Reader
