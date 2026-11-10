import Proof.Inductive.CheckerSort

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- A type is fully inferred, its inferred type reduces to a sort, and its evaluation converts to the expected signature. The sortUniverse returned by sort inference retains its exact structural reading. -/
def CheckedTypeConversion (W : World) (Δ : Ctx) (σ : CEnv) (t : term.Terms)
    (environment : env.Environment) (actual expected : U32) : Prop :=
  ∃ code level index value expectedValue,
    InferD W Δ .full σ actual code ∧
    WhnfD W Δ code (.sort (fun φ => level.eval φ)) ∧
    LevelReads environment.name_keys t.u.levels index level ∧
    EvalD W Δ σ actual value ∧ EvalD W Δ σ expected expectedValue ∧ (ConvD W Δ value expectedValue ∨ ConvD W Δ expectedValue value)

/-- Full sort inference followed by successful comparison establishes a checked signature conversion and preserves the evaluator and term-store invariants. -/
theorem checker_checked_type_conversion {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame)
    {before middle after : check.Checker} {actual expected level G Δ σ locals}
    (inference : check.Checker.infer_sort before actual true = ok (.Ok level, middle))
    (comparison : check.Checker.defeq middle actual expected = ok (.Ok true, after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (hw : Terms.TermsWF before.en.t before.en.env locals)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeActual : Needs.TermScoping W Δ actual) (scopeExpected : Needs.TermScoping W Δ expected) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) locals
      (fun world d _ _ _ => CheckedTypeConversion world d σ after.en.t after.en.env actual expected) := by
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1,
    G1, Δ1, hg1, hf1, inv1, hx1, inferred⟩ :=
    checker_infer_sort_spec core gate inference inv closed hw root below scopeActual level rfl
  dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
  obtain ⟨code, sortUniverse, typing, reduction, levelRead⟩ := inferred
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
  exact ⟨code, sortUniverse, level, value, expectedValue,
    wx2.toWorldExtends.derives closed1 (typing.locals_mono hf2.extends_),
    wx2.toWorldExtends.derives closed1 (reduction.locals_mono hf2.extends_),
    levelRead.mono growth.names growth.levels, evaluation, expectedEvaluation, conversion⟩

/-- Checked signature conversion persists through later term allocation and frame growth. -/
theorem CheckedTypeConversion.transport {W W' Δ Δ' σ t t' environment environment' actual expected}
    (checked : CheckedTypeConversion W Δ σ t environment actual expected)
    (world : WorldExtends W W') (closed : W.Closed)
    (growth : ReadingExtends t t' environment environment') (frame : FrameGrows Δ Δ') :
    CheckedTypeConversion W' Δ' σ t' environment' actual expected := by
  obtain ⟨code, sortUniverse, index, value, expectedValue, typing, reduction, reading,
    evaluation, expectedEvaluation, conversion⟩ := checked
  exact ⟨code, sortUniverse, index, value, expectedValue,
    world.derives closed (typing.locals_mono frame.extends_),
    world.derives closed (reduction.locals_mono frame.extends_),
    reading.mono growth.names growth.levels,
    world.derives closed (evaluation.locals_mono frame.extends_),
    world.derives closed (expectedEvaluation.locals_mono frame.extends_),
    conversion.imp (fun h => world.derives closed (h.locals_mono frame.extends_))
      (fun h => world.derives closed (h.locals_mono frame.extends_))⟩

end Kernel.Proof.Inductive
