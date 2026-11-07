import Proof.Reader.JsonLoopContracts

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Changing the pending stack retains the entire readable arena. -/
theorem json_stack_arena (doc : json.Document) (stack : alloc.vec.Vec U32) :
    JsonArenaExtends doc {doc with stack := stack} := ⟨⟨[],by simp⟩,⟨[],by simp⟩⟩

/-- Pushing a parsed child onto the pending stack consumes its free root slot. -/
theorem json_pending_value {text : Str} {bytes : Slice U8} {before after : json.Document}
    {start stop : Nat} {id : U32} {stack : alloc.vec.Vec U32}
    (hb : JsonBudget before start)
    (hv : JsonValueResult text bytes before start after stop id)
    (hs : alloc.vec.Vec.push after.stack id = ok stack) :
    JsonBudget {after with stack := stack} stop ∧
      JsonArenaExtends before {after with stack := stack} ∧
      stack.val = before.stack.val ++ [id] ∧
      after.links.val.length + stack.val.length + before.items.val.length ≤
        after.items.val.length + before.links.val.length + before.stack.val.length := by
  have hstack := json_vec_push hs
  obtain ⟨_,_,hbudget,hpreserve,he,hbalance,_⟩ := hv
  have hb' := hb.2
  have hbudget' := hbudget.1
  refine ⟨?_,he.trans (json_stack_arena _ _),?_,?_⟩
  · simp only [JsonBudget,hstack,List.length_append,List.length_singleton]
    omega
  · rw [hstack,hpreserve]
  · simp only [hstack,List.length_append,List.length_singleton]
    omega

/-- The last array child and closing delimiter complete a nonempty ordered array suffix. -/
theorem json_array_loop_one {text : Str} {bytes : Slice U8} {before parsed : json.Document}
    {start mid pos stop : Usize} {id : U32} {stack : alloc.vec.Vec U32}
    (hb : JsonBudget before start.val)
    (hv : JsonValueResult text bytes before start.val parsed mid.val id)
    (hp : alloc.vec.Vec.push parsed.stack id = ok stack)
    (hw : json.skip_whitespace bytes mid = ok pos) (hn : 10#u8 ∉ bytes.val)
    (ht : bytes.val[pos.val]? = some 93#u8) (he : stop.val = pos.val+1) :
    JsonArrayLoopResult text bytes before start.val {parsed with stack := stack} stop.val := by
  obtain ⟨hbudget,ha,hs,hbalance⟩ := json_pending_value hb hv hp
  obtain ⟨j,cs,hj,hg,hspan,hleft,hr⟩ := json_value_delimiter hv hw hn ht he (c := ']') rfl
  have hprogress := hv.1
  have hitems := hv.2.2.1.1
  refine ⟨by omega,hr,by dsimp; omega,?_,ha,hbalance,[id],[j],cs,hs,?_,by simp,hspan,.one hg⟩
  · exact ⟨by dsimp at *; omega,hbudget.2⟩
  · exact .cons (jsonValueReads_arena hj (json_stack_arena _ _)) .nil

/-- An array child followed by a comma composes with the recursively parsed remaining children. -/
theorem json_array_loop_more {text : Str} {bytes : Slice U8} {before parsed after : json.Document}
    {start mid pos next stop : Usize} {id : U32} {stack : alloc.vec.Vec U32}
    (hb : JsonBudget before start.val)
    (hv : JsonValueResult text bytes before start.val parsed mid.val id)
    (hp : alloc.vec.Vec.push parsed.stack id = ok stack)
    (hw : json.skip_whitespace bytes mid = ok pos) (hn : 10#u8 ∉ bytes.val)
    (ht : bytes.val[pos.val]? = some 44#u8) (he : next.val = pos.val+1)
    (htail : JsonArrayLoopResult text bytes {parsed with stack := stack} next.val after stop.val) :
    JsonArrayLoopResult text bytes before start.val after stop.val := by
  obtain ⟨_,ha,hs,hbalance⟩ := json_pending_value hb hv hp
  obtain ⟨j,cs,hj,hg,hspan,hleft,hr⟩ := json_value_delimiter hv hw hn ht he (c := ',') rfl
  obtain ⟨hl,hr',hi,hb',ha',hbalance',ids,js,rest,hstack,hchildren,hne,ht,hg'⟩ := htail
  have hprogress := hv.1
  have hext := (json_stack_arena parsed stack).trans ha'
  refine ⟨by omega,hr',hi,hb',ha.trans ha',?_,id::ids,j::js,cs++[',']++rest,?_,?_,by simp,?_,?_⟩
  · dsimp only at hbalance'
    omega
  · dsimp only at hstack
    rw [hstack,hs,List.append_assoc,List.singleton_append]
  · exact .cons (jsonValueReads_arena hj hext) hchildren
  · rw [json_interval_join bytes (by omega : start.val ≤ next.val) (by omega),hspan,ht]
    simp only [jsonUtf8_append,List.append_assoc]
  · exact .cons hg hg' hne

end
end Kernel.Proof.Reader
