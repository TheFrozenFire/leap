import Proof.Inductive.SameTerm

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Every positive comparison flag in a prefix certifies equality of the corresponding supplied and generated rule-body readings. -/
def RuleFlagsSound (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (rhss : List U32) (rules : List env.Rule)
    (flags : List Bool) : Prop :=
  ∀ (index : Nat) (rhs : U32) (rule : env.Rule), flags[index]? = some true → rhss[index]? = some rhs →
    rules[index]? = some rule → SameTerms t environment locals rhs rule.rhs

private theorem flags_push {t environment locals rhss rules flags flag rhs rule}
    (sound : RuleFlagsSound t environment locals rhss rules flags)
    (right : rhss[flags.length]? = some rhs) (expected : rules[flags.length]? = some rule)
    (same : flag = true → SameTerms t environment locals rhs rule.rhs) :
    RuleFlagsSound t environment locals rhss rules (flags ++ [flag]) := by
  intro index rhs' rule' positive hr he
  by_cases old : index < flags.length
  · rw [List.getElem?_append_left old] at positive
    exact sound _ _ _ positive hr he
  · rw [List.getElem?_append_right (by omega)] at positive
    have bound := (List.getElem_of_getElem? positive).choose
    have eq : index = flags.length := by simp only [List.length_singleton] at bound; omega
    subst index
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at positive
    have rhsEq := Option.some.inj (right.symm.trans hr)
    have ruleEq := Option.some.inj (expected.symm.trans he)
    subst rhs'; subst rule'
    exact same positive

private theorem pushed_values {α : Type} {before after : alloc.vec.Vec α} {value : α}
    (h : alloc.vec.Vec.push before value = ok after) : after.val = before.val ++ [value] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem vector_index {α : Type} {values : alloc.vec.Vec α} {index value}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values index = ok value) :
    values.val[index.val]? = some value := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · next found entry => cases Result.ok_injective h; exact entry

/-- The supplied-rule comparison loop produces one flag per right-hand side and justifies every positive flag using the shared structural-comparison memo. -/
theorem supplied_rule_flags (environment : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (input : parse.Input) (storage : ArenaWF input.t.scope.nodes) (rules : alloc.vec.Vec env.Rule) (rhss : alloc.vec.Vec U32) :
    ∀ iter seen flags result,
      iter.start.val = flags.val.length → iter.«end».val = rhss.val.length →
      iter.start.val ≤ iter.«end».val →
      TermPairsSound input.t environment locals seen →
      RuleFlagsSound input.t environment locals rhss.val rules.val flags.val →
      inductive.verify_rec_loop0_loop1 iter input rules rhss seen flags = ok result →
      result.val.length = rhss.val.length ∧
      RuleFlagsSound input.t environment locals rhss.val rules.val result.val := by
  partial_induct inductive.verify_rec_loop0_loop1
  intro rec ih iter seen flags result start finish ordered memo sound h
  dsimp only at h
  unfold core.iter.range.IteratorRange.next at h
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, liftFun2, bind_ok] at h
  split at h
  · next bound =>
    simp only [core.iter.range.UScalarStep.forward_checked] at h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨rhs, hr, h⟩ := bind_eq_ok h
      obtain ⟨rule, he, h⟩ := bind_eq_ok h
      obtain ⟨⟨flag, seen'⟩, hs, h⟩ := bind_eq_ok h
      obtain ⟨flags', hp, h⟩ := bind_eq_ok h
      obtain ⟨memo', same⟩ := same_term_spec input.t environment locals storage _ _ _ _ _ memo hs
      have rhsAt := vector_index hr
      have ruleAt := vector_index he
      have pushed := pushed_values hp
      have sound' : RuleFlagsSound input.t environment locals rhss.val rules.val flags'.val := by
        rw [pushed]
        exact flags_push sound (start ▸ rhsAt) (start ▸ ruleAt) same
      refine ih _ seen' flags' result ?_ ?_ ?_ memo' sound' h
      · rw [pushed]
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      · exact finish
      · scalar_tac
    · next impossible => scalar_tac
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨by scalar_tac, sound⟩

end Kernel.Proof.Inductive
