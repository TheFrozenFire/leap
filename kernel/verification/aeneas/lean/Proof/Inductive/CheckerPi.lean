import Proof.Inductive.CheckerWhnf

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Successful function-type exposure returns readable domain and body handles. Their Π is either the input's syntax or the exact read-back of a weak-head reduct of its evaluation. -/
theorem checker_pi_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before after : check.Checker} {e domain body expr G Δ σ context}
    (h : check.Checker.pi before e = ok (.Ok (domain, body), after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (input : ExprReads before.en.t before.en.env (localTypes context) e expr)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ e) :
    CheckerPost W names G Δ before.en (.Ok (domain, body), after.en) ambient.assignment
      (fun world d _ _ pair => ∃ a b,
        ExprReads after.en.t after.en.env (localTypes context) pair.1 a ∧
        ExprReads after.en.t after.en.env (localTypes context) pair.2 b ∧
        (expr = .forallE a b ∨ ∃ value normal,
          EvalD world d σ e value ∧ WhnfD world d value normal ∧
          CodeReadback world after.en.t after.en.env (localTypes context) d normal (.forallE a b))) := by
  unfold check.Checker.pi at h
  obtain ⟨⟨normalizedResult, normalized⟩, normalization, h⟩ := bind_eq_ok h
  cases normalizedResult with
  | Err error => simp at h
  | Ok handle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, indexed, h⟩ := bind_eq_ok h
    cases node <;> try {
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h }
    case Pi a b =>
      cases Result.ok_injective h
      obtain ⟨world, wx, environment, locals, nodes, levels, wf,
        ghost, frame, hg, hf, invariant, hs, checked⟩ :=
        checker_whnf_spec core extension readback normalization inv closed ambient hw telescope root below scopeInput
      dsimp only at wx environment locals nodes levels wf
      have indexed : (arenaData after.en.t.scope.nodes)[handle.val]? = some (.Pi domain body) := by
        simpa using Terms.node_index indexed
      have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env := by
        refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
        rw [environment]
        exact .refl _
      refine ⟨world, wx, environment, locals, nodes, levels, wf,
        ghost, frame, hg, hf, invariant, hs, ?_⟩
      intro pair positive
      cases positive
      rcases checked handle rfl with same | ⟨value, normal, result, evaluation, reduction, reading, reification⟩
      · subst handle
        obtain ⟨stored, slot, nodeReading⟩ := Terms.exprReads_node (input.mono growth)
        have equal := Option.some.inj (slot.symm.trans indexed)
        subst stored
        cases nodeReading with
        | pi domainRead bodyRead => exact ⟨_, _, domainRead, bodyRead, .inl rfl⟩
      · obtain ⟨stored, slot, nodeReading⟩ := Terms.exprReads_node reading
        have equal := Option.some.inj (slot.symm.trans indexed)
        subst stored
        cases nodeReading with
        | pi domainRead bodyRead =>
          exact ⟨_, _, domainRead, bodyRead, .inr ⟨value, normal, evaluation, reduction, reification⟩⟩

end Kernel.Proof.Inductive
