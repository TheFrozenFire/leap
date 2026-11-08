import Proof.Inductive.RestoreBodyRefinement
import Proof.Inductive.Readings
import Proof.Inductive.AmbientLocals

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Rule readings during nested restoration use the active saved-local assignment; the right-hand side may be opened over those parameters before it is reclosed. -/
structure RestorationRuleReading (terms : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (raw : env.Rule) (rule : Rule) : Prop where
  ctor : CNameReads environment raw.ctor rule.ctor
  fields : raw.nfields.val = rule.nfields
  rhs : ExprReads terms environment locals raw.rhs rule.rhs

/-- A saved-local rule reading survives appended term storage. -/
theorem RestorationRuleReading.mono {terms terms' environment locals raw rule}
    (reading : RestorationRuleReading terms environment locals raw rule)
    (growth : ReadingExtends terms terms' environment environment) :
    RestorationRuleReading terms' environment locals raw rule :=
  ⟨reading.ctor, reading.fields, reading.rhs.mono growth⟩

/-- Closed installed rules also read in the ambient assignment used by restoration. -/
theorem RuleReading.restoration {terms environment raw rule locals}
    (reading : RuleReading terms environment raw rule) :
    RestorationRuleReading terms environment locals raw rule :=
  ⟨reading.ctor, reading.fields, exprReads_assignment_mono reading.rhs (by simp [noLocals])⟩

/-- Constructor renaming and binder restoration of one computation rule retain its declared field count. -/
def RestoredRule (m : Restoration) (generated restored : Rule) : Prop :=
  restored.ctor = ((m.constructors.find? (fun c => c.auxiliary == generated.ctor)).map
    NestedConstructor.original).getD generated.ctor ∧
  restored.nfields = generated.nfields ∧ RestoresBinders m generated.rhs restored.rhs

/-- Constructor-map lookup and its unchanged fallback read as the mathematical rule-constructor renaming. -/
theorem restoration_rule_constructor {terms environment locals nested recmap m handle nm}
    (model : RestorationReading terms environment locals nested recmap m)
    (reading : CNameReads environment handle nm) :
    CNameReads environment
      (((nested.ctor_mapping.val.find? (fun p => decide (p.1 = handle))).map
        (fun p => p.2.1)).getD handle)
      (((m.constructors.find? (fun c => c.auxiliary == nm)).map
        NestedConstructor.original).getD nm) := by
  have selected := model.constructor_find reading
  cases raw : nested.ctor_mapping.val.find? (fun p => decide (p.1 = handle)) <;>
    cases math : m.constructors.find? (fun c => c.auxiliary == nm) <;>
    simp only [raw, math, FindReading] at selected ⊢
  · exact reading
  · exact selected.2.2.1

/-- The rule-restoration loop restores every remaining right-hand side and constructor in order, retains its accumulated prefix and every field count, and preserves parser framing and the complete term-store invariant. -/
theorem restore_recursor_rules_refines (locals : U32 → Option ConLeche.Expr)
    (nested : inductive.Nested) (recmap : Slice (U32 × U32)) (m : Restoration) :
    ∀ iter before acc nested' after out rules accumulated,
      RestorationReading before.t before.env locals nested recmap m →
      Terms.StoreInvariant before.t before.env locals →
      List.Forall₂ (RestorationRuleReading before.t before.env locals) iter.val rules →
      List.Forall₂ (RestorationRuleReading before.t before.env locals) acc.val accumulated →
      inductive.Nested.restore_recursor_loop recmap iter nested before acc = ok (.inl (nested', after, out)) →
      nested' = nested ∧ after = {before with t := after.t, checks := after.checks} ∧
      Terms.StoreInvariant after.t before.env locals ∧
      ReadingExtends before.t after.t before.env before.env ∧
      ∃ restored, List.Forall₂ (RestoredRule m) rules restored ∧
        List.Forall₂ (RestorationRuleReading after.t before.env locals) out.val (accumulated ++ restored) := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro rec ih iter before acc nested' after out rules accumulated model hw inputs prefixRead h
  dsimp only at h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · next empty =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    rw [empty] at inputs
    cases inputs
    exact ⟨rfl, rfl, hw, Terms.readingExtends_refl _ _, [], .nil, by simpa using prefixRead⟩
  · next raw remaining entries =>
    rw [entries] at inputs
    cases inputs with
    | cons first rest =>
      rename_i original tail
      simp only [bind_ok, core.slice.Slice.iter, Aeneas.Std.bind_assoc] at h
      obtain ⟨⟨found, restIter⟩, search, h⟩ := bind_eq_ok h
      have rawFind := slice_find_spec
        inductive.Nested.restore_recursor.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2Shared0TupleU32U32U32Bool
        raw.ctor (fun p : U32 × U32 × U32 => decide (p.1 = raw.ctor)) (fun _ => rfl) _ _ _ search
      simp only [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at rawFind
      obtain ⟨renamed, renameCall, h⟩ := bind_eq_ok h
      have renameEq : renamed = (((nested.ctor_mapping.val.find? (fun p => decide (p.1 = raw.ctor))).map
          (fun p => p.2.1)).getD raw.ctor) := by
        rw [← rawFind]
        cases found <;> simpa [core.option.Option.map_or,
          inductive.Nested.restore_recursor.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0TupleU32U32U32U32.call_once]
          using (Result.ok_injective renameCall).symm
      obtain ⟨⟨verdict, middle⟩, restoreCall, h⟩ := bind_eq_ok h
      cases verdict with
      | Err error => simp at h
      | Ok body =>
        obtain ⟨frame, invariant, growth, restoredBody, bodyRead, restored⟩ :=
          restore_binders_expression_spec model hw first.rhs restoreCall
        have middleEnv : middle.env = before.env := by rw [frame]
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        let restoredRule : Rule := ⟨((m.constructors.find? (fun c => c.auxiliary == original.ctor)).map
          NestedConstructor.original).getD original.ctor, original.nfields, restoredBody⟩
        have ruleRead : RestorationRuleReading middle.t before.env locals
            {raw with ctor := renamed, rhs := body} restoredRule := by
          refine ⟨?_, first.fields, bodyRead⟩
          rw [renameEq]
          exact restoration_rule_constructor model first.ctor
        have appended : List.Forall₂ (RestorationRuleReading middle.t middle.env locals)
            pushed.val (accumulated ++ [restoredRule]) := by
          rw [Levels.vec_push_val push]
          simpa only [middleEnv] using List.rel_append
            (prefixRead.imp (fun _ _ r => r.mono growth)) (.cons ruleRead .nil)
        obtain ⟨nestedEq, finalFrame, finalInvariant, finalGrowth, restoredTail, relations, readings⟩ :=
          ih _ middle pushed nested' after out tail (accumulated ++ [restoredRule])
            (by simpa only [middleEnv] using model.mono growth)
            (by simpa only [middleEnv] using invariant)
            (by simpa only [middleEnv, alloc.vec.Vec.from_val] using rest.imp (fun _ _ r => r.mono growth)) appended h
        refine ⟨nestedEq, ?_, ?_, ?_, restoredRule :: restoredTail,
          .cons ⟨rfl, rfl, restored⟩ relations, ?_⟩
        · rw [finalFrame, frame]
        · simpa only [middleEnv] using finalInvariant
        · exact Terms.readingExtends_trans growth (by simpa only [middleEnv] using finalGrowth)
        · simpa only [middleEnv, List.append_assoc, List.singleton_append] using readings


/-- Early exit from rule restoration carries a Rust error, so its declaration-valued branch cannot be mistaken for a successfully restored recursor. -/
theorem restore_recursor_rules_error (recmap : Slice (U32 × U32)) (nested : inductive.Nested) :
    ∀ iter before acc verdict after,
      inductive.Nested.restore_recursor_loop recmap iter nested before acc = ok (.inr (verdict, after)) →
      ∀ declaration, verdict ≠ .Ok declaration := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro rec ih iter before acc verdict after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => simp at h
  | some rule =>
    iterate 3
      obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨result, middle⟩, _, h⟩ := bind_eq_ok h
    cases result with
    | Err error => cases Result.ok_injective h; simp
    | Ok value =>
      obtain ⟨pushed, _, h⟩ := bind_eq_ok h
      exact ih next middle pushed verdict after h

end Kernel.Proof.Inductive
