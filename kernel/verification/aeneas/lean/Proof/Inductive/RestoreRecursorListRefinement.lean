import Proof.Inductive.RestoreRecursorRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Complete saved-local recursor readings survive appended term and universe arenas. -/
theorem RestorationRecursorReading.mono {terms terms' environment locals raw recursor}
    (reading : RestorationRecursorReading terms environment locals raw recursor)
    (growth : ReadingExtends terms terms' environment environment) :
    RestorationRecursorReading terms' environment locals raw recursor := by
  obtain ⟨np, ni, nm, minors, rules, parent, kind, hparent, hnp, hni, hnm, hminors, readings⟩ := reading.kind
  exact ⟨reading.nm, reading.params, reading.type.mono growth, np, ni, nm, minors, rules, parent,
    kind, hparent, hnp, hni, hnm, hminors, readings.imp (fun _ _ r => r.mono growth)⟩

/-- The recursor-restoration loop preserves its accumulated prefix and restores every remaining declaration in order, with exact complete readings and the mathematical recursor relation. -/
theorem restore_recursors_loop_refines (locals : U32 → Option ConLeche.Expr)
    (nested : inductive.Nested) (recmap : Slice (U32 × U32)) (m : Restoration) :
    ∀ iter before acc out after recursors accumulated,
      RestorationReading before.t before.env locals nested recmap m →
      Terms.StoreInvariant before.t before.env locals →
      List.Forall₂ (RestorationRecursorReading before.t before.env locals) iter.val recursors →
      List.Forall₂ (RestorationRecursorReading before.t before.env locals) acc.val accumulated →
      inductive.Nested.restore_recursors_loop recmap iter nested before acc = ok (.Ok out, after) →
      after = {before with t := after.t, checks := after.checks} ∧
      Terms.StoreInvariant after.t before.env locals ∧
      ReadingExtends before.t after.t before.env before.env ∧
      ∃ restored, List.Forall₂ (RestoredRecursor m) recursors restored ∧
        List.Forall₂ (RestorationRecursorReading after.t before.env locals) out.val (accumulated ++ restored) := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro rec ih iter before acc out after recursors accumulated model hw inputs prefixRead h
  dsimp only at h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · next empty =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    rw [empty] at inputs
    cases inputs
    exact ⟨rfl, hw, Terms.readingExtends_refl _ _, [], .nil, by simpa using prefixRead⟩
  · next raw remaining entries =>
    rw [entries] at inputs
    cases inputs with
    | cons first rest =>
      rename_i original tail
      simp only [bind_ok] at h
      obtain ⟨⟨verdict, middle⟩, restoreCall, h⟩ := bind_eq_ok h
      cases verdict with
      | Err error => simp at h
      | Ok restoredRaw =>
        obtain ⟨frame, invariant, growth, _, _, restoredRecursor, restoredRead, restored⟩ :=
          restore_recursor_refines model hw first restoreCall
        have middleEnv : middle.env = before.env := by rw [frame]
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        have appended : List.Forall₂ (RestorationRecursorReading middle.t middle.env locals)
            pushed.val (accumulated ++ [restoredRecursor]) := by
          rw [Levels.vec_push_val push]
          simpa only [middleEnv] using List.rel_append
            (prefixRead.imp (fun _ _ r => r.mono growth)) (.cons restoredRead .nil)
        obtain ⟨finalFrame, finalInvariant, finalGrowth, restoredTail, relations, readings⟩ :=
          ih _ middle pushed out after tail (accumulated ++ [restoredRecursor])
            (by simpa only [middleEnv] using model.mono growth)
            (by simpa only [middleEnv] using invariant)
            (by simpa only [middleEnv, alloc.vec.Vec.from_val] using rest.imp (fun _ _ r => r.mono growth)) appended h
        refine ⟨?_, ?_, ?_, restoredRecursor :: restoredTail, .cons restored relations, ?_⟩
        · rw [finalFrame, frame]
        · simpa only [middleEnv] using finalInvariant
        · exact Terms.readingExtends_trans growth (by simpa only [middleEnv] using finalGrowth)
        · simpa only [middleEnv, List.append_assoc, List.singleton_append] using readings

/-- Public nested recursor restoration implements the complete mathematical declaration-list restoration and preserves the full term-store invariant. Its result list has exactly the source order and length. -/
theorem restore_recursors_refines {locals nested recmap m before after generated out recursors}
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (inputs : List.Forall₂ (RestorationRecursorReading before.t before.env locals) generated.val recursors)
    (h : inductive.Nested.restore_recursors nested before generated recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    out.val.length = generated.val.length ∧
    ∃ restored, List.Forall₂ (RestoredRecursor m) recursors restored ∧
      List.Forall₂ (RestorationRecursorReading after.t before.env locals) out.val restored := by
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
  have same : iter = generated := Result.ok_injective
    (by simpa only [alloc.vec.IntoIteratorVec.into_iter] using iteration.symm)
  subst iter
  obtain ⟨frame, invariant, growth, restored, relations, readings⟩ :=
    restore_recursors_loop_refines locals nested recmap m generated before _ out after recursors []
      model hw inputs (by simp [alloc.vec.Vec.new]) h
  refine ⟨frame, invariant, growth, ?_, restored, relations, ?_⟩
  · calc
      out.val.length = restored.length := by simpa only [List.nil_append] using readings.length_eq
      _ = recursors.length := relations.length_eq.symm
      _ = generated.val.length := inputs.length_eq.symm
  · simpa only [List.nil_append] using readings

end Kernel.Proof.Inductive
