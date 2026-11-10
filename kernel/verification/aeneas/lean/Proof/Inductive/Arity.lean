import Proof.Inductive.Syntax
import Proof.Terms.Reading
import Proof.Terms.Storage
import Proof.Terms.Interning
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The generated arity loop counts precisely the syntactic Π prefix of the read expression, in addition to its accumulator. -/
theorem pi_arity_loop_spec (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (hw : ArenaWF t.scope.nodes) :
    ∀ e arity out x, ExprReads t env locals e x →
      inductive.pi_arity_loop t e arity = ok out → out.val = arity.val + piArity x := by
  partial_induct inductive.pi_arity_loop
  intro rec ih e arity out x hr h
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hslot : (arenaData t.scope.nodes)[e.val]? = some node := by
    simpa using Terms.node_index hnode hw
  obtain ⟨stored, hstored, hn⟩ := Terms.exprReads_node hr
  have he : node = stored := Option.some.inj (hslot.symm.trans hstored)
  subst node
  cases hn <;> simp only at h
  all_goals try (cases Result.ok_injective h; simp [piArity])
  next a b A B hA hB =>
    obtain ⟨next, hnext, h⟩ := bind_eq_ok h
    have hadd := UScalar.add_equiv arity 1#usize
    rw [hnext] at hadd
    simp only [Result.match.ok] at hadd
    have hs := ih b next out B hB h
    have hv : next.val = arity.val + 1 := by scalar_tac
    simp only [piArity]
    omega

/-- The public generated arity query agrees with the mathematical constructor-arity function. -/
theorem pi_arity_spec {t env locals e out x} (hw : ArenaWF t.scope.nodes) (hr : ExprReads t env locals e x)
    (h : inductive.pi_arity t e = ok out) : out.val = piArity x := by
  simpa using pi_arity_loop_spec t env locals hw e 0#usize out x hr h

end Kernel.Proof.Inductive
