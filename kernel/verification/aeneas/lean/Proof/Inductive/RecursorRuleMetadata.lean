import Proof.Inductive.IteratorRemaining
import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The opened fields and recursive-argument telescopes used to construct one minor premise and computation rule. -/
abbrev ConstructorArguments := alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)

/-- A generated computation rule retains its actual constructor and the number of opened constructor fields. -/
theorem recursor_rule_metadata {recursors before ctor fields recursive minor rule after}
    (h : inductive.Recursors.rule recursors before ctor fields recursive minor = ok (rule, after)) :
    rule.ctor = ctor ∧ rule.nfields.val = fields.val.length := by
  unfold inductive.Recursors.rule at h
  repeat' dependency_step h
  all_goals cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private abbrev RulesIterator := core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
  (core.slice.iter.Iter ConstructorArguments)

private def ruleArguments (iter : RulesIterator) : List (inductive.Ctor × ConstructorArguments) :=
  (iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i)

private theorem rules_next : NextRemaining
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter inductive.Ctor)
      (core.iter.traits.iterator.IteratorSliceIter ConstructorArguments)) ruleArguments :=
  zip_next_remaining _ _ _ _ (slice_next_remaining _) (slice_next_remaining _)

/-- The generated rules loop selects exactly the constructors of its parent, in input order, and records each opened field count. -/
theorem recursor_rules_loop_metadata (recursors : inductive.Recursors) (k : Bool) (parent : U32) (first : Usize) :
    ∀ iter before accumulated result after,
      inductive.Recursors.rules_loop recursors iter k before parent first accumulated = ok (result, after) →
      result.val.map (fun rule => (rule.ctor, rule.nfields.val)) =
        accumulated.val.map (fun rule => (rule.ctor, rule.nfields.val)) ++
          ((ruleArguments iter).filter (fun entry => entry.1.induct == parent)).map
            (fun entry => (entry.1.d.name, entry.2.1.val.length)) := by
  partial_induct inductive.Recursors.rules_loop
  intro rec ih iter before accumulated result after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := rules_next _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective h
    simp [remaining]
  | some pair =>
    rcases pair with ⟨ctor, fields, recursive⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [remaining]
    split at h
    · next different =>
      have key : ctor.induct ≠ parent := by simpa using different
      simpa [key] using ih _ _ _ _ _ h
    · next equal =>
      have key : ctor.induct = parent := by scalar_tac
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨rule, checked⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨pushed, push, h⟩ := bind_eq_ok h
      obtain ⟨ctorEq, fieldsEq⟩ := recursor_rule_metadata call
      have tail := ih _ _ _ _ _ h
      rw [Levels.vec_push_val push, List.map_append, List.map_singleton] at tail
      simpa [key, ctorEq, fieldsEq, alloc.vec.Vec.deref, List.append_assoc] using tail

/-- The generated computation-rule vector has exactly the constructor names and opened field counts selected from the constructor/minor-premise zip. -/
theorem recursor_rules_metadata {recursors before parent ctors arguments first rules after}
    (h : inductive.Recursors.rules recursors before parent ctors arguments first = ok (rules, after)) :
    rules.val.map (fun rule => (rule.ctor, rule.nfields.val)) =
      ((ctors.val.zip arguments.val).filter (fun entry => entry.1.induct == parent)).map
        (fun entry => (entry.1.d.name, entry.2.1.val.length)) := by
  unfold inductive.Recursors.rules at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa [ruleArguments, alloc.vec.Vec.new] using recursor_rules_loop_metadata _ _ _ _ _ _ _ _ _ h

end Kernel.Proof.Inductive
