import Proof.Reader.JsonArena

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A returning vector push appends exactly one item. -/
theorem json_vec_push {α : Type} {v out : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp! only at h
  split at h
  · cases Result.ok_injective h
    simp
  · simp at h

/-- Extending links from a drain transfers every remaining link in order. -/
theorem json_drain_extend (remaining : List U32) :
    ∀ (links out : alloc.vec.Vec U32),
      StdModel.extendLoop (StdModel.drainIterator U32 alloc.alloc.Global) ⟨remaining⟩ links = ok out →
      out.val = links.val ++ remaining := by
  induction remaining with
  | nil =>
    intro links out h
    conv at h => lhs; rw [StdModel.extendLoop.eq_def]
    simp only [StdModel.drainIterator, StdModel.drainNext, bind_ok] at h
    cases Result.ok_injective h
    simp
  | cons id rest ih =>
    intro links out h
    conv at h => lhs; rw [StdModel.extendLoop.eq_def]
    simp only [StdModel.drainIterator, StdModel.drainNext, bind_ok] at h
    obtain ⟨next, hp, h⟩ := bind_eq_ok h
    rw [ih next out h, json_vec_push hp]
    simp only [List.append_assoc, List.singleton_append]

/-- Closing a container transfers precisely its stack suffix to links and restores the stack prefix. -/
theorem json_close_result {before after : json.Document} {base : Usize} {first len : U32}
    (hbase : base.val ≤ before.stack.val.length)
    (hbound : before.links.val.length + before.stack.val.length ≤ U32.max)
    (h : json.Document.close before base = ok ((first,len),after)) :
    after.items = before.items ∧ after.links.val = before.links.val ++ before.stack.val.drop base.val ∧
      after.stack.val = before.stack.val.take base.val ∧ first.val = before.links.val.length ∧
      len.val = before.stack.val.length-base.val ∧ JsonArenaExtends before after := by
  unfold json.Document.close at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨drain,stack⟩, hd, h⟩ := bind_eq_ok h
  have hd' : drain.remaining = before.stack.val.drop base.val ∧ stack.val = before.stack.val.take base.val := by
    unfold alloc.vec.Vec.drain at hd
    simp only [      core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
      bind_ok, alloc.vec.Vec.len_val] at hd
    split at hd
    · cases Result.ok_injective hd
      simp
    · simp at hd
  dsimp! only at h
  obtain ⟨links, he, h⟩ := bind_eq_ok h
  have hlinks : links.val = before.links.val ++ drain.remaining := by
    unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend at he
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at he
    exact json_drain_extend drain.remaining before.links links he
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsub := UScalar.sub_equiv (UScalar.cast .U32 (alloc.vec.Vec.len links))
    (UScalar.cast .U32 (alloc.vec.Vec.len before.links))
  rw [hl] at hsub
  simp only [Result.match.ok] at hsub
  have hf : (UScalar.cast .U32 (alloc.vec.Vec.len before.links)).val = before.links.val.length := by scalar_tac
  have hlen : links.val.length = before.links.val.length + (before.stack.val.length-base.val) := by
    rw [hlinks, hd'.1, List.length_append, List.length_drop]
  refine ⟨rfl, by simpa only [hd'.1] using hlinks, hd'.2, hf, ?_, ?_⟩
  · have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len links)).val = links.val.length := by scalar_tac
    scalar_tac
  · exact ⟨⟨[], by simp⟩, ⟨before.stack.val.drop base.val, by simp only [hlinks, hd'.1]⟩⟩

end

end Kernel.Proof.Reader
