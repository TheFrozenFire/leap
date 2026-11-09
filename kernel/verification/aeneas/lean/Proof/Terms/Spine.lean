import Proof.Terms.SmallArgs
import Proof.Terms.Structural

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The spine traversal collects arguments in reverse order after its accumulator. -/
theorem spine_loop_spec {t env locals} (storage : ArenaWF t.scope.nodes) :
    ∀ e args head out x xs, ArgsWF args → ExprReads t env locals e x →
      List.Forall₂ (ExprReads t env locals) (argsData args) xs →
      verified_structural.spine_loop t.scope.nodes e args = ok (head, out) →
      ArgsWF out ∧ ExprReads t env locals head x.getAppFn ∧
        List.Forall₂ (ExprReads t env locals) (argsData out) (xs ++ x.getAppArgs.reverse) := by
  partial_induct verified_structural.spine_loop
  intro rec ih e args head out x xs hw hr ha h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  obtain ⟨flag, hf, h⟩ := bind_eq_ok h
  have hi : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hn storage
  obtain ⟨stored, hs, hx⟩ := exprReads_node hr
  have he : node = stored := Option.some.inj (hi.symm.trans hs)
  subst node
  cases flag with
  | false =>
    cases Result.ok_injective h
    cases hx <;> simp_all [ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs]
  | true =>
    simp only [lift, bind_ok] at h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hi : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hn storage
    have he : node = stored := Option.some.inj (hi.symm.trans hs)
    subst node
    cases hx <;> simp_all
    next f a F A hF hA =>
      obtain ⟨next, hp, h⟩ := bind_eq_ok h
      obtain ⟨hw', hv⟩ := args_push_spec hw hp
      have ha' : List.Forall₂ (ExprReads t env locals) (argsData next) (xs ++ [A]) := by
        rw [hv]
        exact List.rel_append ha (.cons hA .nil)
      obtain ⟨hw'', hh, hs⟩ := ih f next head out F (xs ++ [A]) hw' hF ha' h
      exact ⟨hw'', hh, by simpa [ConLeche.Expr.getAppArgs, List.reverse_append, List.append_assoc] using hs⟩

/-- The public spine query returns the con-leche head and its arguments in application order. -/
theorem spine_spec {t env locals e x head args}
    (storage : ArenaWF t.scope.nodes)
    (hr : ExprReads t env locals e x)
    (h : term.Terms.spine t e = ok (head, args)) :
    ArgsWF args ∧ ExprReads t env locals head x.getAppFn ∧
      List.Forall₂ (ExprReads t env locals) (argsData args) x.getAppArgs := by
  unfold term.Terms.spine at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  unfold verified_structural.spine at h
  obtain ⟨empty, hn, h⟩ := bind_eq_ok h
  obtain ⟨⟨head', collected⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨result, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, he⟩ := args_new_spec hn
  obtain ⟨hw', hh, ha⟩ := spine_loop_spec storage e empty head collected x [] hw hr
    (by rw [he]; exact .nil) hs
  obtain ⟨hw'', hv⟩ := args_reverse_spec hw' hv
  refine ⟨hw'', hh, ?_⟩
  rw [hv]
  simpa using List.rel_reverse ha

end Kernel.Proof.Terms
