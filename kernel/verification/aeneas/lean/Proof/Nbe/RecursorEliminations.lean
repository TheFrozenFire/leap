import Proof.Nbe.EliminationTyping
import Proof.Nbe.ReductionTyping

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- The leading applications and the suffix starting at the first projection reconstruct the actual eliminations. -/
theorem leadingArgs_reconstruct (eliminations : List CElim) :
    appElims (leadingArgs eliminations).1 ++ (leadingArgs eliminations).2 = eliminations := by
  induction eliminations with
  | nil => rfl
  | cons elimination rest ih =>
    cases elimination with
    | app argument => simpa [leadingArgs, appElims] using congrArg (CElim.app argument :: ·) ih
    | proj handle index => rfl

/-- Cutting the leading applications retains every later application and projection in order. -/
theorem leadingArgs_cut (eliminations : List CElim) (count : Nat) :
    appElims ((leadingArgs eliminations).1.take count) ++
      (appElims ((leadingArgs eliminations).1.drop count) ++ (leadingArgs eliminations).2) = eliminations := by
  unfold appElims
  rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
  exact leadingArgs_reconstruct eliminations

/-- A checked recursor application retains the full continuation after its major premise, for the
application itself or for the tag variant a value-typing memo typed. -/
theorem VTypeD.recursor_continuation {W frame handle levels eliminations result} (count : Nat)
    (typed : VTypeD W frame .full (.neutral (.const handle levels .Recursor) eliminations) result) :
    ∃ head' first' rest' initial middle,
      (head' = .const handle levels .Recursor ∧
          first' = appElims ((leadingArgs eliminations).1.take count) ∧
          rest' = appElims ((leadingArgs eliminations).1.drop count) ++ (leadingArgs eliminations).2 ∨
        CHead.TagVariant W.ClassFits (.const handle levels .Recursor) head' ∧
          CElim.TagVariants W.ClassFits (appElims ((leadingArgs eliminations).1.take count)) first' ∧
          CElim.TagVariants W.ClassFits
            (appElims ((leadingArgs eliminations).1.drop count) ++ (leadingArgs eliminations).2) rest') ∧
      Derives W frame (.headTy .full head' initial) ∧
      Derives W frame (.spine .full (.neutral head' []) initial first' middle) ∧
      Derives W frame (.spine .full (.neutral head' first') middle rest' result) := by
  have reindexed := typed
  rw [← leadingArgs_cut eliminations count] at reindexed
  exact reindexed.neutral_continuation

/-- The iota rule's actual RHS applications split after the leading parameters, motives, minors and constructor fields. The remaining applications and projections are one executable continuation. -/
theorem Derives.recursor_elimination_segments {W frame handle levels eliminations result}
    (rulesTyped : RecursorRulesTyped W)
    (reduced : Derives W frame
      (.step (.neutral (.const handle levels .Recursor) eliminations) result)) :
    ∃ declaration np ni nm minors rules k parent rule,
    ∃ (constructorArguments : List CVal) (rhs prefixResult : CVal),
      W.decl handle = some declaration ∧
      declaration.kind = .Recursor np ni nm minors rules k parent ∧
      declaration.params.length = levels.length ∧
      rule ∈ rules.val ∧ Nonempty (CheckedRuleTyping W handle declaration rule) ∧
      rule.nfields.val ≤ constructorArguments.length ∧
      EvalD W frame (CEnv.root declaration.params levels) rule.rhs rhs ∧
      Derives W frame (.applyElims rhs
        (appElims ((leadingArgs eliminations).1.take (np.val + nm.val + minors.val) ++
          constructorArguments.drop (constructorArguments.length - rule.nfields.val))) prefixResult) ∧
      Derives W frame (.applyElims prefixResult
        (appElims ((leadingArgs eliminations).1.drop (np.val + nm.val + minors.val + ni.val + 1)) ++
          (leadingArgs eliminations).2) result) := by
  cases reduced with
  | @stepIota Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd
      cparent cparams fields rhs r1 r declared kind arity major kCheck eta exposed literal arguments selected
      constructor constructorKind fieldsEq count check evaluated applied rest =>
    have member := List.mem_of_find?_eq_some selected
    have composed : Derives W frame (.applyElims rhs
        (appElims ((leadingArgs eliminations).1.take (np.val + nm.val + nmin.val) ++
          cargs.drop (cargs.length - rule.nfields.val)) ++
        (appElims ((leadingArgs eliminations).1.drop (np.val + nm.val + nmin.val + ni.val + 1)) ++
          (leadingArgs eliminations).2)) result) := by
      simpa only [appElims, List.map_append, List.append_assoc] using applied.applyElims_compose rest
    obtain ⟨prefixResult, appliedPrefix, appliedRest⟩ := composed.applyElims_split
    exact ⟨d, np, ni, nm, nmin, rules, k, induct, rule, cargs, rhs, prefixResult,
      declared, kind, arity, member,
      rulesTyped _ _ _ _ _ _ _ _ _ _ declared kind member,
      by have fieldCount := congrArg (fun size : Usize => size.val) fieldsEq; omega,
      evaluated, appliedPrefix, appliedRest⟩
  | stepQuot tag => rcases tag with impossible | impossible <;> cases impossible

end Kernel.Proof.Nbe
