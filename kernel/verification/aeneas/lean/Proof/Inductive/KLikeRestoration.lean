import Proof.Inductive.KLikeMetadata
import Proof.Inductive.RestoreRecursorRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Keeping the K flag and the ordered field counts preserves the singleton, field-free rule condition, independently of names and bodies. -/
theorem kLike_of_rule_counts {original restored : env.Decl} {np ni nm minors rules k parent np' ni' nm' minors' rules' parent'}
    (originalKind : original.kind = .Recursor np ni nm minors rules k parent)
    (restoredKind : restored.kind = .Recursor np' ni' nm' minors' rules' k parent')
    (counts : rules'.val.map (fun rule => rule.nfields.val) = rules.val.map (fun rule => rule.nfields.val))
    (good : KLikeGood original) : KLikeGood restored := by
  intro a b c d rs p kind
  rw [restoredKind] at kind
  cases kind
  obtain ⟨rule, single, zero⟩ := good _ _ _ _ _ _ originalKind
  rw [single, List.map_cons, List.map_nil, zero] at counts
  have length : rules'.val.length = 1 := by
    have equal := congrArg List.length counts
    simpa using equal
  obtain ⟨rule', singleton⟩ := List.length_eq_one_iff.mp length
  refine ⟨rule', singleton, ?_⟩
  rw [singleton] at counts
  exact (List.cons.inj counts).1

private theorem reading_field_counts {terms environment locals raw rules}
    (readings : List.Forall₂ (RestorationRuleReading terms environment locals) raw rules) :
    raw.map (fun rule => rule.nfields.val) = rules.map Rule.nfields := by
  induction readings with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, head.fields, ih]

private theorem restored_field_counts {model original restored}
    (relations : List.Forall₂ (RestoredRule model) original restored) :
    restored.map Rule.nfields = original.map Rule.nfields := by
  induction relations with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, head.2.1, ih]

/-- Nested recursor restoration preserves the K-like metadata condition through its actual type and rule restoration calls. Its input certificate is independent of subsequent restored-type and computation-rule validation. -/
theorem restore_recursor_kLike {locals nested recmap model before after raw out recursor}
    (reading : RestorationReading before.t before.env locals nested recmap model)
    (invariant : Terms.StoreInvariant before.t before.env locals)
    (input : RestorationRecursorReading before.t before.env locals raw recursor)
    (good : KLikeGood raw)
    (run : inductive.Nested.restore_recursor nested before raw recmap = ok (.Ok out, after)) :
    KLikeGood out := by
  obtain ⟨_, _, _, _, _, restored, output, relation⟩ :=
    restore_recursor_refines reading invariant input run
  obtain ⟨np, ni, nm, minors, rules, parent, originalKind, _, _, _, _, _, originalRules⟩ := input.kind
  obtain ⟨np', ni', nm', minors', rules', parent', restoredKind, _, _, _, _, _, restoredRules⟩ := output.kind
  obtain ⟨_, _, _, _, _, _, _, flag, _, relatedRules⟩ := relation
  rw [flag] at restoredKind
  apply kLike_of_rule_counts originalKind restoredKind _ good
  have counts : restored.rules.map Rule.nfields = recursor.rules.map Rule.nfields :=
    restored_field_counts (show List.Forall₂ (RestoredRule model) recursor.rules restored.rules from relatedRules)
  exact (reading_field_counts restoredRules).trans (counts.trans (reading_field_counts originalRules).symm)

end Kernel.Proof.Inductive
