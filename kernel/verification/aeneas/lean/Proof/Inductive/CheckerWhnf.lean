import Proof.Inductive.CheckerInfer

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- The checker either retains its input term or returns the read-back of a weak-head reduct of its evaluation. The entire normalization and quotation sequence preserves declaration lookup, term-level locals and both invariants in a terms-only extended world. -/
theorem checker_whnf_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before : check.Checker} {e out G Δ σ context}
    (h : check.Checker.whnf before e = ok out)
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ e) :
    CheckerPost W names G Δ before.en (out.1, out.2.en) ambient.assignment
      (fun world d _ _ result => result = e ∨ ∃ value normal expr,
        EvalD world d σ e value ∧ WhnfD world d value normal ∧
        ExprReads out.2.en.t out.2.en.env (localTypes context) result expr ∧
        CodeReadback world out.2.en.t out.2.en.env (localTypes context) d normal expr) := by
  unfold check.Checker.whnf at h
  obtain ⟨fast, _, h⟩ := bind_eq_ok h
  cases fast with
  | true =>
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨W, .refl _ _ _, rfl, rfl, List.prefix_refl _, List.prefix_refl _, hw,
      G, Δ, .refl _ _, .refl _, inv, .refl _, by intro result positive; cases positive; exact .inl rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨result, evaluated⟩, evalCall, h⟩ := bind_eq_ok h
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, evaluatedCode⟩ :=
      checker_eval_term_terms (core W) extension evalCall inv hw root below scopeInput.bound
    dsimp only at env1 locals1 nodes1 levels1 hw1
    cases result with
    | Err error =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      exact ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
        G1, Δ1, hg1, hf1, inv1, hx1, by simp⟩
    | Ok handle =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨value, reading, valueScope, usable, evaluation⟩ := evaluatedCode handle rfl
      have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
      have origin := hf1.usable (checker_term_origin inv e)
      have valueBelow : value.Below Δ1.depth := valueScope _ below1
      have valueUsable : G1.UsableVal Δ1 handle := usable _ origin
      have eval1 : EvalD W1 Δ1 σ e value :=
        wx1.toWorldExtends.derives closed (evaluation.here inv1.current origin)
      have closed1 := wx1.closed closed hw1 inv1.world
      obtain ⟨⟨result, normalized⟩, whnfCall, h⟩ := bind_eq_ok h
      have normalizedPost := Needs.whnf (core W1) evaluated handle _ whnfCall
        G1 Δ1 value inv1 reading valueBelow valueUsable
      obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, hw2,
        G2, Δ2, hg2, hf2, inv2, hx2, normalCode⟩ :=
        extension.strengthen W1 G1 Δ1 evaluated _ ambient.assignment _ inv1 hw1 (.whnf whnfCall) normalizedPost
      dsimp only at env2 locals2 nodes2 levels2 hw2
      have wx2' : TermsWorldExtends W1 W2 evaluated.t normalized.t before.en.env := by
        simpa only [env1] using wx2
      have growth2 : ReadingExtends evaluated.t normalized.t before.en.env before.en.env :=
        ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
      have both := wx1.trans wx2' nodes1 levels1 growth2
      cases result with
      | Err error =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases Result.ok_injective h
        exact ⟨W2, both, env2.trans env1, locals2.trans locals1,
          nodes1.trans nodes2, levels1.trans levels2, hw2,
          G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, by simp⟩
      | Ok normalHandle =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨normal, normalReading, normalScope, normalUsable, reduction⟩ := normalCode normalHandle rfl
        have normalBelow : normal.Below Δ2.depth := normalScope _ (by rw [hf2.depth]; exact valueBelow)
        have normalOrigin := hf2.usable valueUsable
        have normalUsable' : G2.UsableVal Δ2 normalHandle := normalUsable _ normalOrigin
        have eval2 : EvalD W2 Δ2 σ e value :=
          wx2.toWorldExtends.derives closed1 (eval1.locals_mono hf2.extends_)
        have whnf2 : WhnfD W2 Δ2 value normal :=
          wx2.toWorldExtends.derives closed1 (reduction.here inv2.current normalOrigin)
        have closed2 := wx2.closed closed1 hw2 inv2.world
        have growth : ReadingExtends before.en.t normalized.t before.en.env normalized.env := by
          refine ⟨arenaExtends_of_prefix (nodes1.trans nodes2),
            arenaExtends_of_prefix (levels1.trans levels2), ?_⟩
          rw [env2, env1]
          exact .refl _
        have telescope2 : LocalContextReads normalized.t normalized.env normalized.locals.val context := by
          rw [locals2, locals1]
          exact localContextReads_mono telescope growth
        obtain ⟨⟨verdict, quoted⟩, quoteCall, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨W3, G3, Δ3, wx3, storage3, hg3, hf3, inv3, hx3, hw3, quotedCode⟩ :=
          readback W2 G2 Δ2 normalized normalHandle normal _ context ambient inv2 normalReading
            normalBelow normalUsable' telescope2 hw2 quoteCall
        have wx3' : TermsWorldExtends W2 W3 normalized.t quoted.t before.en.env := by
          simpa only [env2, env1] using wx3
        have growth3 : ReadingExtends normalized.t quoted.t before.en.env before.en.env :=
          ⟨arenaExtends_of_prefix storage3.nodes, arenaExtends_of_prefix storage3.levels, .refl _⟩
        refine ⟨W3, both.trans wx3' (nodes1.trans nodes2) (levels1.trans levels2) growth3,
          storage3.environment.trans (env2.trans env1), storage3.locals.trans (locals2.trans locals1),
          (nodes1.trans nodes2).trans storage3.nodes, (levels1.trans levels2).trans storage3.levels, hw3,
          G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2),
          (hf1.trans hf2).trans hf3, inv3, (hx1.trans hx2).trans hx3, ?_⟩
        intro result positive
        obtain ⟨expr, exprRead, reification⟩ := quotedCode result positive
        exact .inr ⟨value, normal, expr,
          wx3.toWorldExtends.derives closed2 (eval2.locals_mono hf3.extends_),
          wx3.toWorldExtends.derives closed2 (whnf2.locals_mono hf3.extends_), exprRead, reification⟩

end Kernel.Proof.Inductive
