import Proof.Terms.Interning

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The head and arity query agrees with the mathematical application's head and argument count. -/
theorem head_arity_loop_spec {t env locals} (hw : ArenaWF t.scope.nodes) :
    ∀ e count out x, ExprReads t env locals e x →
      verified_structural.head_arity_loop t.scope.nodes e count = ok out →
      ExprReads t env locals out.1 x.getAppFn ∧
        out.2.val = count.val + x.getAppArgs.length := by
  partial_induct verified_structural.head_arity_loop
  intro rec ih e count out x hr h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  obtain ⟨flag, hf, h⟩ := bind_eq_ok h
  have hi : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hn hw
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
    have hi : (arenaData t.scope.nodes)[e.val]? = some node := by simpa using node_index hn hw
    have he : node = stored := Option.some.inj (hi.symm.trans hs)
    subst node
    cases hx <;> simp_all
    next f a F A hF hA =>
      obtain ⟨next, hc, h⟩ := bind_eq_ok h
      obtain ⟨hr', hv⟩ := ih f next out.1 out.2 F hF h
      refine ⟨hr', ?_⟩
      have hn := UScalar.add_equiv count 1#usize
      rw [hc] at hn
      simp only [Result.match.ok] at hn
      rw [hv, hn.2.1]
      simp [ConLeche.Expr.getAppArgs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The public head/arity wrapper returns the con-leche spine head and arity. -/
theorem head_arity_spec {t env locals e x head count}
    (hw : ArenaWF t.scope.nodes)
    (hr : ExprReads t env locals e x)
    (h : term.Terms.head_arity t e = ok (head, count)) :
    ExprReads t env locals head x.getAppFn ∧ count.val = x.getAppArgs.length := by
  unfold term.Terms.head_arity at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok,
    verified_structural.head_arity] at h
  simpa using head_arity_loop_spec hw e 0#usize (head, count) x hr h

end Kernel.Proof.Terms
