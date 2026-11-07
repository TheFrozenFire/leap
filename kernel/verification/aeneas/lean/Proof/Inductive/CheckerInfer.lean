import Proof.Inductive.CheckerDefeq

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Term-level inference followed by read-back returns the mathematical read-back of its inferred code. Inference and quotation may each append terms; the final world and frame contain the full inference derivation, and both evaluator and term-store invariants hold on Rust success and error. -/
theorem checker_infer_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before : check.Checker} {e checking out G Δ σ context}
    (h : check.Checker.infer before e checking = ok out)
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : Needs.TermScoping W Δ e) :
    CheckerPost W names G Δ before.en (out.1, out.2.en) ambient.assignment
      (fun world d _ _ result => ∃ code expr,
        InferD world d (if checking then .full else .io) σ e code ∧
        ExprReads out.2.en.t out.2.en.env (localTypes context) result expr ∧
        CodeReadback world out.2.en.t out.2.en.env (localTypes context) d code expr) := by
  unfold check.Checker.infer at h
  obtain ⟨⟨result, inferred⟩, inferCall, h⟩ := bind_eq_ok h
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
    G1, Δ1, hg1, hf1, inv1, hx1, inferredCode⟩ :=
    checker_infer_term_terms (core W) extension inferCall inv hw root below scopeInput.bound
  dsimp only at env1 locals1 nodes1 levels1 hw1
  cases result with
  | Err error =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    exact ⟨W1, wx1, env1, locals1, nodes1, levels1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, by simp⟩
  | Ok handle =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨code, reading, codeScope, usable, typing⟩ := inferredCode handle rfl
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have origin := hf1.usable (checker_term_origin inv e)
    have codeBelow : code.Below Δ1.depth := codeScope _ below1
    have codeUsable : G1.UsableVal Δ1 handle := usable _ origin
    have growth : ReadingExtends before.en.t inferred.t before.en.env inferred.env := by
      refine ⟨arenaExtends_of_prefix nodes1, arenaExtends_of_prefix levels1, ?_⟩
      rw [env1]
      exact .refl _
    have telescope1 : LocalContextReads inferred.t inferred.env inferred.locals.val context := by
      rw [locals1]
      exact localContextReads_mono telescope growth
    have typing1 : InferD W1 Δ1 (if checking then .full else .io) σ e code :=
      wx1.toWorldExtends.derives closed (typing.here inv1.current origin)
    have closed1 := wx1.closed closed hw1 inv1.world
    obtain ⟨⟨verdict, quoted⟩, quoteCall, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨W2, G2, Δ2, wx2, storage2, hg2, hf2, inv2, hx2, hw2, quotedCode⟩ :=
      readback W1 G1 Δ1 inferred handle code _ context ambient inv1 reading codeBelow codeUsable
        telescope1 hw1 quoteCall
    have wx2' : TermsWorldExtends W1 W2 inferred.t quoted.t before.en.env := by
      simpa only [env1] using wx2
    have growth2 : ReadingExtends inferred.t quoted.t before.en.env before.en.env :=
      ⟨arenaExtends_of_prefix storage2.nodes, arenaExtends_of_prefix storage2.levels, .refl _⟩
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2,
      storage2.environment.trans env1, storage2.locals.trans locals1,
      nodes1.trans storage2.nodes, levels1.trans storage2.levels, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
    intro result positive
    obtain ⟨expr, exprRead, reification⟩ := quotedCode result positive
    exact ⟨code, expr,
      wx2.toWorldExtends.derives closed1 (typing1.locals_mono hf2.extends_),
      exprRead, reification⟩

end Kernel.Proof.Inductive
