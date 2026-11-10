import Proof.Inductive.CheckerInfer
import Proof.Inductive.ReadbackTransport

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- A fully checked term has an inferred type with an exact mathematical read-back, and its evaluated code converts to the expected term's evaluated code in one world and frame. -/
def CheckedConversion (W : World) (Δ : Ctx) (σ : CEnv) (t : term.Terms)
    (environment : env.Environment) (locals : U32 → Option ConLeche.Expr) (actual expected : U32) : Prop :=
  ∃ typeCode typeHandle typeExpr value expectedValue,
    InferD W Δ .full σ actual typeCode ∧
    ExprReads t environment locals typeHandle typeExpr ∧
    CodeReadback W t environment locals Δ typeCode typeExpr ∧
    EvalD W Δ σ actual value ∧ EvalD W Δ σ expected expectedValue ∧ (ConvD W Δ value expectedValue ∨ ConvD W Δ expectedValue value)

/-- Checking a term and then accepting its comparison with an expected body establishes `CheckedConversion` in the final world. This is the composition used for every nonstructural supplied-rule comparison. -/
theorem checker_checked_conversion {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names)
    {before middle after : check.Checker} {actual expected type G Δ σ context}
    (inference : check.Checker.infer before actual true = ok (.Ok type, middle))
    (comparison : check.Checker.defeq middle actual expected = ok (.Ok true, after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeActual : Needs.TermScoping W Δ actual) (scopeExpected : Needs.TermScoping W Δ expected) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => CheckedConversion world d σ after.en.t after.en.env
        (localTypes context) actual expected) := by
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1,
    G1, Δ1, hg1, hf1, inv1, hx1, inferred⟩ :=
    checker_infer_spec core readback inference inv closed ambient hw telescope root below scopeActual
      type rfl
  dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
  obtain ⟨code, expr, typing, exprRead, reification⟩ := inferred
  have closed1 := wx1.closed closed hw1 inv1.world
  have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
  obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2,
    G2, Δ2, hg2, hf2, inv2, hx2, converted⟩ :=
    checker_defeq_terms_spec core comparison inv1 closed1 hw1 (root.mono hx1) below1
      (scopeActual.transport wx1.toWorldExtends closed hf1)
      (scopeExpected.transport wx1.toWorldExtends closed hf1) true rfl
  dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
  obtain ⟨value, expectedValue, evaluation, expectedEvaluation, conversion⟩ := converted rfl
  have growth : ReadingExtends middle.en.t after.en.t middle.en.env after.en.env := by
    refine ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, ?_⟩
    rw [env2]
    exact .refl _
  have wx2' : TermsWorldExtends W1 W2 middle.en.t after.en.t before.en.env := by
    simpa only [env1] using wx2
  have growth' : ReadingExtends middle.en.t after.en.t before.en.env before.en.env :=
    ⟨growth.nodes, growth.levels, .refl _⟩
  intro result positive
  refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth', env2.trans env1,
    locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, carry1.trans carry2 locals1, hw2,
    G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, ?_⟩
  exact ⟨code, type, expr, value, expectedValue,
    wx2.toWorldExtends.derives closed1 (typing.locals_mono hf2.extends_),
    exprRead.mono growth, reification.transport wx2.toWorldExtends closed1 growth hf2,
    evaluation, expectedEvaluation, conversion⟩

/-- A checked comparison retains its type read-back and all three derivations under a later terms-only phase at fixed binder depth. -/
theorem CheckedConversion.transport {W W' Δ Δ' σ t t' environment environment' locals actual expected}
    (checked : CheckedConversion W Δ σ t environment locals actual expected)
    (world : WorldExtends W W') (closed : W.Closed)
    (growth : ReadingExtends t t' environment environment') (frame : FrameGrows Δ Δ') :
    CheckedConversion W' Δ' σ t' environment' locals actual expected := by
  obtain ⟨code, type, expr, value, expectedValue, typing, reading, reification,
    evaluation, expectedEvaluation, conversion⟩ := checked
  exact ⟨code, type, expr, value, expectedValue,
    world.derives closed (typing.locals_mono frame.extends_), reading.mono growth,
    reification.transport world closed growth frame,
    world.derives closed (evaluation.locals_mono frame.extends_),
    world.derives closed (expectedEvaluation.locals_mono frame.extends_),
    conversion.imp (fun h => world.derives closed (h.locals_mono frame.extends_))
      (fun h => world.derives closed (h.locals_mono frame.extends_))⟩

end Kernel.Proof.Inductive
