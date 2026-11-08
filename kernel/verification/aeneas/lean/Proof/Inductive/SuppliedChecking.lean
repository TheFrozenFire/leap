import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The exact successful checker calls for supplied right-hand sides. A structural-equality flag skips the check; every other rule is fully inferred and positively compared with the generated right-hand side. -/
inductive SuppliedRuleChecks : check.Checker → List ((U32 × env.Rule) × Bool) → check.Checker → Prop
  | nil {checker} : SuppliedRuleChecks checker [] checker
  | same {before after rhs expected rest} : SuppliedRuleChecks before rest after →
      SuppliedRuleChecks before (((rhs, expected), true) :: rest) after
  | checked {before middle next after rhs expected type rest} :
      check.Checker.infer before rhs true = ok (.Ok type, middle) →
      check.Checker.defeq middle rhs expected.rhs = ok (.Ok true, next) →
      SuppliedRuleChecks next rest after →
      SuppliedRuleChecks before (((rhs, expected), false) :: rest) after

private abbrev RuleIterator := core.iter.adapters.zip.Zip
  (core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter env.Rule))
  (core.slice.iter.Iter Bool)

private def ruleRemaining (iter : RuleIterator) : List ((U32 × env.Rule) × Bool) :=
  ((iter.fst.fst.slice.val.drop iter.fst.fst.i).zip
    (iter.fst.snd.slice.val.drop iter.fst.snd.i)).zip
    (iter.snd.slice.val.drop iter.snd.i)

private theorem rule_next_remaining : NextRemaining
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.iter.traits.iterator.IteratorSliceIter U32)
        (core.iter.traits.iterator.IteratorSliceIter env.Rule))
      (core.iter.traits.iterator.IteratorSliceIter Bool)) ruleRemaining :=
  zip_next_remaining _ _ _ _
    (zip_next_remaining _ _ _ _ (slice_next_remaining _) (slice_next_remaining _))
    (slice_next_remaining _)

/-- The supplied-rule loop executes exactly the checks in its remaining zipped iterator, in order. -/
theorem check_supplied_rules_loop_spec :
    ∀ iter before after,
      inductive.check_supplied_rules_loop iter before = ok (.Ok (), after) →
      SuppliedRuleChecks before (ruleRemaining iter) after := by
  partial_induct inductive.check_supplied_rules_loop
  intro rec ih iter before after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := rule_next_remaining _ _ _ hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    rw [remaining]
    exact .nil
  | some item =>
    rcases item with ⟨⟨rhs, expected⟩, same⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    rw [remaining]
    cases same with
    | true => exact .same (ih _ _ _ h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨inferred, middle⟩, hi, h⟩ := bind_eq_ok h
      cases inferred with
      | Err error => simp at h
      | Ok type =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨converted, next⟩, hc, h⟩ := bind_eq_ok h
        cases converted with
        | Err error => simp at h
        | Ok verdict =>
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases verdict with
          | false => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
          | true => exact .checked hi hc (ih _ _ _ h)

/-- Successful supplied-rule checking covers the three slices' zip. Equal lengths are established by the caller's recursor metadata checks. -/
theorem check_supplied_rules_spec {before after rhss generated same}
    (h : inductive.check_supplied_rules before rhss generated same = ok (.Ok (), after)) :
    SuppliedRuleChecks before ((rhss.val.zip generated.val).zip same.val) after := by
  unfold inductive.check_supplied_rules at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa only [ruleRemaining, List.drop_zero] using check_supplied_rules_loop_spec _ _ _ h

/-- Every rule covered by a successful supplied-rule check is either flagged structurally equal or has both its actual full inference and positive conversion calls. -/
theorem SuppliedRuleChecks.coverage {before after entries}
    (h : SuppliedRuleChecks before entries after) :
    ∀ entry ∈ entries, entry.2 = true ∨ ∃ start middle next type,
      check.Checker.infer start entry.1.1 true = ok (.Ok type, middle) ∧
      check.Checker.defeq middle entry.1.1 entry.1.2.rhs = ok (.Ok true, next) := by
  induction h with
  | nil => simp
  | same _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl rfl
    · exact ih entry he
  | checked hi hc _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr ⟨_, _, _, _, hi, hc⟩
    · exact ih entry he

/-- The supplied recursor's type is either structurally equal or fully checked as a type and positively compared with the generated signature, before its rules are checked. -/
inductive SuppliedRecursorChecks (tySame : Bool) (actual : U32) (expected : env.Decl)
    (entries : List ((U32 × env.Rule) × Bool)) : check.Checker → check.Checker → Prop
  | same {before after} : tySame = true → SuppliedRuleChecks before entries after →
      SuppliedRecursorChecks tySame actual expected entries before after
  | checked {before middle next after level} : tySame = false →
      check.Checker.infer_sort before actual true = ok (.Ok level, middle) →
      check.Checker.defeq middle actual expected.ty = ok (.Ok true, next) →
      SuppliedRuleChecks next entries after →
      SuppliedRecursorChecks tySame actual expected entries before after

/-- Successful supplied-recursors comparison follows the structural-equality flags and performs every required type, rule and conversion check. -/
theorem check_supplied_recursor_spec {before after tySame actual expected rhss generated same}
    (h : inductive.check_supplied_recursor before tySame actual expected rhss generated same = ok (.Ok (), after)) :
    SuppliedRecursorChecks tySame actual expected ((rhss.val.zip generated.val).zip same.val) before after := by
  unfold inductive.check_supplied_recursor at h
  cases tySame with
  | true => exact .same rfl (check_supplied_rules_spec h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨inferred, middle⟩, hi, h⟩ := bind_eq_ok h
    cases inferred with
    | Err error => simp at h
    | Ok level =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨converted, next⟩, hc, h⟩ := bind_eq_ok h
      cases converted with
      | Err error => simp at h
      | Ok verdict =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases verdict with
        | true => exact .checked rfl hi hc (check_supplied_rules_spec h)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
          repeat' first
            | (solve | simp at h)
            | (obtain ⟨_, _, h⟩ := bind_eq_ok h)

end Kernel.Proof.Inductive
