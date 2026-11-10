import Proof.Inductive.CheckedConversion
import Proof.Inductive.SuppliedChecking

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- Successful supplied-rule checking gives, for each rule in order, either its structural-equality flag or a full typing and conversion judgment in the final world and frame. Every intervening inference, read-back and conversion preserves the arena readings and invariants. -/
theorem SuppliedRuleChecks.refines {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names)
    {before after entries} (checks : SuppliedRuleChecks before entries after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.1.1 ∧
      Needs.TermScoping W Δ entry.1.2.rhs) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall (fun entry => entry.2 = true ∨
        CheckedConversion world d σ after.en.t after.en.env (localTypes context)
          entry.1.1 entry.1.2.rhs) entries) := by
  induction checks generalizing W G Δ with
  | nil =>
    intro _ _
    exact ⟨W, .refl _ _ _, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      Needs.StoreInvariantPreserved.of_storage rfl rfl, hw,
      G, Δ, .refl _ _, .refl _, inv, .refl _, trivial⟩
  | same tail ih =>
    obtain ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, checked⟩ :=
      ih inv closed hw telescope root below (fun entry member => scopeInput entry (by simp [member])) () rfl
    intro result positive
    refine ⟨world, wx, environment, locals, nodes, levels, carry, wf,
      ghost, frame, hg, hf, invariant, hs, ?_⟩
    show List.Forall _ (_ :: _)
    rw [List.forall_cons]
    exact ⟨.inl rfl, checked⟩
  | @checked start middle next final rhs expected type rest inference comparison tail ih =>
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, checked⟩ :=
      checker_checked_conversion core readback inference comparison inv closed ambient hw telescope root below
        (scopeInput ((rhs, expected), false) (by simp)).1
        (scopeInput ((rhs, expected), false) (by simp)).2 () rfl
    dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
    have head := checked
    have closed1 := wx1.closed closed hw1 inv1.world
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have growth1 : ReadingExtends start.en.t next.en.t start.en.env next.en.env := by
      refine ⟨arenaExtends_of_prefix nodes1, arenaExtends_of_prefix levels1, ?_⟩
      rw [env1]
      exact .refl _
    have telescope1 : LocalContextReads next.en.t next.en.env next.en.locals.val context := by
      rw [locals1]
      exact localContextReads_mono telescope growth1
    obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2,
      G2, Δ2, hg2, hf2, inv2, hx2, checkedTail⟩ :=
      ih inv1 closed1 hw1 telescope1 (root.mono hx1) below1
        (fun entry member => ⟨(scopeInput entry (by simp [member])).1.transport wx1.toWorldExtends closed hf1,
          (scopeInput entry (by simp [member])).2.transport wx1.toWorldExtends closed hf1⟩) () rfl
    dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
    have growth2 : ReadingExtends next.en.t final.en.t next.en.env final.en.env := by
      refine ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, ?_⟩
      rw [env2]
      exact .refl _
    have wx2' : TermsWorldExtends W1 W2 next.en.t final.en.t start.en.env := by
      simpa only [env1] using wx2
    have growth2' : ReadingExtends next.en.t final.en.t start.en.env start.en.env :=
      ⟨growth2.nodes, growth2.levels, .refl _⟩
    intro result positive
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2', env2.trans env1,
      locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, carry1.trans carry2 locals1, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
    show List.Forall _ (_ :: _)
    rw [List.forall_cons]
    exact ⟨.inr (head.transport wx2.toWorldExtends closed1 growth2 hf2), checkedTail⟩

/-- The actual supplied-rule entry point refines ordered full checking and conversion, rather than only recording its checker calls. -/
theorem check_supplied_rules_refines {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names)
    {before after rhss generated same G Δ σ context}
    (h : inductive.check_supplied_rules before rhss generated same = ok (.Ok (), after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ ((rhss.val.zip generated.val).zip same.val),
      Needs.TermScoping W Δ entry.1.1 ∧ Needs.TermScoping W Δ entry.1.2.rhs) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall (fun entry => entry.2 = true ∨
        CheckedConversion world d σ after.en.t after.en.env (localTypes context)
          entry.1.1 entry.1.2.rhs) ((rhss.val.zip generated.val).zip same.val)) :=
  (check_supplied_rules_spec h).refines core readback inv closed ambient hw telescope root below scopeInput

end Kernel.Proof.Inductive
